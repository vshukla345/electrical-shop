"""Mini-ERP for an electrical goods / automation shop.

FastAPI + SQLite. The owner (password) works on "/"; counter staff can use a second password with fewer rights.
  * Stock       - items with spec, brand and barcode, low-stock alerts, stock in/out history, coil -> metre packs
  * Billing     - counter bill with GST included in the price, per-customer special rates, quotations that become bills
  * Khata       - credit customers (electricians, contractors): what they owe, payments, WhatsApp reminder queue
  * Returns     - credit notes for goods brought back (stock goes back, balance or refund adjusted)
  * Buying      - suppliers, purchase bills (stock + average buying price) and what the shop owes
  * Reports     - profit, and a GST summary for the accountant (Excel); data and database backup downloads
  * Warranty    - find a sold product by serial number or customer phone and see if it is still covered
  * Optional    - a public price-list page (/shop) and a daily summary to the owner on Telegram

Prices are GST-inclusive (MRP style). The invoice shows the taxable value and the GST inside the price.
Nothing here files GST returns or makes e-invoices - the GST report is a summary to hand to an accountant.
"""
import calendar
import csv
import hashlib
import hmac
import io
import json
import os
import re
import secrets
import sqlite3
import tempfile
import threading
import time
import urllib.error
import urllib.request
import zipfile
import xml.etree.ElementTree as ET
from collections import defaultdict, deque
from contextlib import contextmanager
from datetime import date, datetime, timedelta, timezone
from pathlib import Path
from typing import Literal

from fastapi import Cookie, Depends, FastAPI, HTTPException, Request, Response
from fastapi.responses import FileResponse
from starlette.background import BackgroundTask
from xml.sax.saxutils import escape as xml_escape
from pydantic import BaseModel, Field, ValidationError, field_validator

BASE = Path(__file__).parent
DB_PATH = os.environ.get("ELEC_DB", str(BASE / "electrical.db"))
OWNER_PASSWORD = os.environ.get("ELEC_OWNER_PASSWORD", "elec12345")
ENV_NAME = os.environ.get("ELEC_NAME", "").strip()
ENV_PHONE = os.environ.get("ELEC_PHONE", "").strip()
ENV_ADDRESS = os.environ.get("ELEC_ADDRESS", "").strip()
ENV_GSTIN = os.environ.get("ELEC_GSTIN", "").strip().upper()
# Counter staff: a second password that can bill but cannot see buying prices, profit, suppliers or settings.
STAFF_PASSWORD = os.environ.get("ELEC_STAFF_PASSWORD", "")
# Optional daily summary for the owner on Telegram (the owner makes a bot with @BotFather).
TELEGRAM_TOKEN = os.environ.get("ELEC_TELEGRAM_TOKEN", "").strip()
TELEGRAM_CHAT = os.environ.get("ELEC_TELEGRAM_CHAT", "").strip()
TELEGRAM_API = os.environ.get("ELEC_TELEGRAM_API", "https://api.telegram.org").rstrip("/")
try:
    DIGEST_HOUR = max(0, min(23, int(os.environ.get("ELEC_DIGEST_HOUR", "9") or 9)))
except ValueError:
    DIGEST_HOUR = 9

IST = timezone(timedelta(hours=5, minutes=30))          # India has no daylight saving
GST_RATES = (0, 0.25, 3, 5, 12, 18, 28)
UNITS = ("pcs", "m", "coil", "box", "pack", "kg", "set", "pair", "roll")
WHOLE_UNITS = ("pcs", "coil", "box", "pack", "set", "pair", "roll")   # cannot be sold in fractions
MODES = ("CASH", "UPI", "CARD", "BANK", "CHEQUE")
MAX_MONEY = 10_000_000
IMPORT_MAX_BYTES = 3_000_000
IMPORT_MAX_ROWS = 5000
GSTIN_RE = re.compile(r"\d{2}[A-Z]{5}\d{4}[A-Z][1-9A-Z]Z[0-9A-Z]")
DEFAULT_DUES_TEXT = ("Hello {name}, this is a gentle reminder from {shop}. "
                     "Your pending balance is {amount}. Please pay at your convenience. Thank you.")

if OWNER_PASSWORD == "elec12345":
    print("WARNING: using the default owner password - set ELEC_OWNER_PASSWORD before going online")
if STAFF_PASSWORD and STAFF_PASSWORD == OWNER_PASSWORD:
    print("WARNING: ELEC_STAFF_PASSWORD equals the owner password - staff login is switched off")
    STAFF_PASSWORD = ""

app = FastAPI(title="Electrical shop", docs_url=None, redoc_url=None)


def today() -> date:
    return datetime.now(IST).date()


def now_iso() -> str:
    return datetime.now(IST).isoformat(timespec="seconds")


def r2(x: float) -> float:
    return round(x + 0.0, 2)


def r3(x: float) -> float:
    return round(x + 0.0, 3)


def add_months(d: date, months: int) -> date:
    y, m = divmod(d.month - 1 + months, 12)
    y += d.year
    m += 1
    return date(y, m, min(d.day, calendar.monthrange(y, m)[1]))


# ---------------------------------------------------------------- database
@contextmanager
def db():
    con = sqlite3.connect(DB_PATH, timeout=10)
    con.row_factory = sqlite3.Row
    con.execute("PRAGMA foreign_keys=ON")
    try:
        yield con
        con.commit()
    except BaseException:
        con.rollback()
        raise
    finally:
        con.close()


def meta_get(con, key: str, default: str = "") -> str:
    r = con.execute("SELECT value FROM meta WHERE key=?", (key,)).fetchone()
    return r["value"] if r else default


def meta_set(con, key: str, value: str) -> None:
    con.execute("INSERT OR REPLACE INTO meta(key, value) VALUES (?,?)", (key, value))


def get_settings(con) -> dict:
    return {
        "name": meta_get(con, "name") or ENV_NAME or "My Electrical Shop",
        "phone": meta_get(con, "phone", ENV_PHONE),
        "address": meta_get(con, "address", ENV_ADDRESS),
        "gstin": meta_get(con, "gstin", ENV_GSTIN),
        "footer": meta_get(con, "footer", "Thank you for your purchase!"),
        "dues_text": meta_get(con, "dues_text") or DEFAULT_DUES_TEXT,
        "public_catalog": meta_get(con, "public_catalog") == "1",
    }


MORE_TABLES = """
CREATE UNIQUE INDEX IF NOT EXISTS idx_items_barcode ON items(barcode) WHERE barcode != '';
CREATE TABLE IF NOT EXISTS suppliers (
    id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT NOT NULL, phone TEXT NOT NULL DEFAULT '', gstin TEXT NOT NULL DEFAULT '',
    address TEXT NOT NULL DEFAULT '', notes TEXT NOT NULL DEFAULT '', opening_balance REAL NOT NULL DEFAULT 0, created_at TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS purchases (
    id INTEGER PRIMARY KEY AUTOINCREMENT, supplier_id INTEGER NOT NULL REFERENCES suppliers(id),
    invoice_no TEXT NOT NULL DEFAULT '', purchase_date TEXT NOT NULL, subtotal REAL NOT NULL, discount REAL NOT NULL DEFAULT 0,
    total REAL NOT NULL, taxable REAL NOT NULL, gst REAL NOT NULL, paid REAL NOT NULL DEFAULT 0, mode TEXT NOT NULL DEFAULT 'CASH',
    note TEXT NOT NULL DEFAULT '', status TEXT NOT NULL DEFAULT 'ACTIVE', cancelled_at TEXT, created_at TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS purchase_lines (
    id INTEGER PRIMARY KEY AUTOINCREMENT, purchase_id INTEGER NOT NULL REFERENCES purchases(id) ON DELETE CASCADE,
    item_id INTEGER NOT NULL REFERENCES items(id), name TEXT NOT NULL, spec TEXT NOT NULL DEFAULT '', brand TEXT NOT NULL DEFAULT '',
    unit TEXT NOT NULL, qty REAL NOT NULL, rate REAL NOT NULL, gst_rate REAL NOT NULL, hsn TEXT NOT NULL DEFAULT '',
    line_total REAL NOT NULL, taxable REAL NOT NULL, gst REAL NOT NULL);
CREATE TABLE IF NOT EXISTS supplier_payments (
    id INTEGER PRIMARY KEY AUTOINCREMENT, supplier_id INTEGER NOT NULL REFERENCES suppliers(id),
    purchase_id INTEGER REFERENCES purchases(id), amount REAL NOT NULL, mode TEXT NOT NULL, note TEXT NOT NULL DEFAULT '',
    paid_on TEXT NOT NULL, created_at TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS credit_notes (
    id INTEGER PRIMARY KEY AUTOINCREMENT, bill_id INTEGER NOT NULL REFERENCES bills(id), customer_id INTEGER REFERENCES customers(id),
    customer_name TEXT NOT NULL DEFAULT '', customer_phone TEXT NOT NULL DEFAULT '', customer_gstin TEXT NOT NULL DEFAULT '',
    note_date TEXT NOT NULL, total REAL NOT NULL, taxable REAL NOT NULL, gst REAL NOT NULL, refund REAL NOT NULL DEFAULT 0,
    mode TEXT NOT NULL DEFAULT 'CASH', reason TEXT NOT NULL DEFAULT '', created_at TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS credit_note_lines (
    id INTEGER PRIMARY KEY AUTOINCREMENT, note_id INTEGER NOT NULL REFERENCES credit_notes(id) ON DELETE CASCADE,
    bill_line_id INTEGER NOT NULL REFERENCES bill_lines(id), item_id INTEGER NOT NULL REFERENCES items(id),
    name TEXT NOT NULL, spec TEXT NOT NULL DEFAULT '', brand TEXT NOT NULL DEFAULT '', unit TEXT NOT NULL, qty REAL NOT NULL,
    gst_rate REAL NOT NULL, hsn TEXT NOT NULL DEFAULT '', line_total REAL NOT NULL, taxable REAL NOT NULL, gst REAL NOT NULL,
    cost REAL NOT NULL DEFAULT 0, restock INTEGER NOT NULL DEFAULT 1);
CREATE TABLE IF NOT EXISTS quotes (
    id INTEGER PRIMARY KEY AUTOINCREMENT, customer_id INTEGER REFERENCES customers(id),
    customer_name TEXT NOT NULL DEFAULT '', customer_phone TEXT NOT NULL DEFAULT '', quote_date TEXT NOT NULL, valid_until TEXT NOT NULL,
    subtotal REAL NOT NULL, discount REAL NOT NULL DEFAULT 0, total REAL NOT NULL, taxable REAL NOT NULL, gst REAL NOT NULL,
    note TEXT NOT NULL DEFAULT '', status TEXT NOT NULL DEFAULT 'OPEN', bill_id INTEGER, created_at TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS quote_lines (
    id INTEGER PRIMARY KEY AUTOINCREMENT, quote_id INTEGER NOT NULL REFERENCES quotes(id) ON DELETE CASCADE,
    item_id INTEGER NOT NULL REFERENCES items(id), name TEXT NOT NULL, spec TEXT NOT NULL DEFAULT '', brand TEXT NOT NULL DEFAULT '',
    unit TEXT NOT NULL, qty REAL NOT NULL, rate REAL NOT NULL, gst_rate REAL NOT NULL, hsn TEXT NOT NULL DEFAULT '',
    line_total REAL NOT NULL, taxable REAL NOT NULL, gst REAL NOT NULL);
CREATE TABLE IF NOT EXISTS customer_prices (
    customer_id INTEGER NOT NULL REFERENCES customers(id) ON DELETE CASCADE,
    item_id INTEGER NOT NULL REFERENCES items(id) ON DELETE CASCADE, price REAL NOT NULL, PRIMARY KEY (customer_id, item_id));
CREATE INDEX IF NOT EXISTS idx_cnl_billline ON credit_note_lines(bill_line_id);
CREATE INDEX IF NOT EXISTS idx_cn_bill ON credit_notes(bill_id);
CREATE INDEX IF NOT EXISTS idx_cn_cust ON credit_notes(customer_id);
CREATE INDEX IF NOT EXISTS idx_pur_sup ON purchases(supplier_id);
CREATE INDEX IF NOT EXISTS idx_suppay_sup ON supplier_payments(supplier_id);
CREATE INDEX IF NOT EXISTS idx_quotes_status ON quotes(status);
"""


def init_db() -> None:
    with db() as con:
        con.executescript(
            """
            CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS items (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL, spec TEXT NOT NULL DEFAULT '', brand TEXT NOT NULL DEFAULT '',
                category TEXT NOT NULL DEFAULT '', unit TEXT NOT NULL DEFAULT 'pcs',
                sell_price REAL NOT NULL, cost_price REAL NOT NULL DEFAULT 0,
                gst_rate REAL NOT NULL DEFAULT 18, hsn TEXT NOT NULL DEFAULT '',
                warranty_months INTEGER NOT NULL DEFAULT 0, low_stock REAL NOT NULL DEFAULT 0,
                stock REAL NOT NULL DEFAULT 0, active INTEGER NOT NULL DEFAULT 1, created_at TEXT NOT NULL,
                parent_id INTEGER REFERENCES items(id) ON DELETE SET NULL, parent_qty REAL NOT NULL DEFAULT 0);
            CREATE UNIQUE INDEX IF NOT EXISTS idx_items_uniq ON items(lower(name), lower(spec), lower(brand));
            CREATE TABLE IF NOT EXISTS customers (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL, phone TEXT NOT NULL UNIQUE, kind TEXT NOT NULL DEFAULT 'retail',
                address TEXT NOT NULL DEFAULT '', gstin TEXT NOT NULL DEFAULT '', notes TEXT NOT NULL DEFAULT '',
                created_at TEXT NOT NULL, opening_balance REAL NOT NULL DEFAULT 0);
            CREATE TABLE IF NOT EXISTS bills (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                customer_id INTEGER REFERENCES customers(id),
                customer_name TEXT NOT NULL DEFAULT '', customer_phone TEXT NOT NULL DEFAULT '',
                customer_gstin TEXT NOT NULL DEFAULT '', customer_address TEXT NOT NULL DEFAULT '',
                bill_date TEXT NOT NULL, subtotal REAL NOT NULL, discount REAL NOT NULL DEFAULT 0,
                total REAL NOT NULL, taxable REAL NOT NULL, gst REAL NOT NULL,
                paid REAL NOT NULL DEFAULT 0, mode TEXT NOT NULL DEFAULT 'CASH', note TEXT NOT NULL DEFAULT '',
                status TEXT NOT NULL DEFAULT 'ACTIVE', cancelled_at TEXT, cancel_reason TEXT NOT NULL DEFAULT '',
                created_at TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS bill_lines (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                bill_id INTEGER NOT NULL REFERENCES bills(id) ON DELETE CASCADE,
                item_id INTEGER NOT NULL REFERENCES items(id),
                name TEXT NOT NULL, spec TEXT NOT NULL DEFAULT '', brand TEXT NOT NULL DEFAULT '',
                unit TEXT NOT NULL, qty REAL NOT NULL, rate REAL NOT NULL, gst_rate REAL NOT NULL,
                hsn TEXT NOT NULL DEFAULT '', line_total REAL NOT NULL, taxable REAL NOT NULL, gst REAL NOT NULL,
                serial TEXT NOT NULL DEFAULT '', warranty_until TEXT);
            CREATE TABLE IF NOT EXISTS payments (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                customer_id INTEGER NOT NULL REFERENCES customers(id),
                bill_id INTEGER REFERENCES bills(id), amount REAL NOT NULL, mode TEXT NOT NULL,
                note TEXT NOT NULL DEFAULT '', paid_on TEXT NOT NULL, created_at TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS stock_moves (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                item_id INTEGER NOT NULL REFERENCES items(id) ON DELETE CASCADE,
                qty REAL NOT NULL, reason TEXT NOT NULL, ref TEXT NOT NULL DEFAULT '',
                note TEXT NOT NULL DEFAULT '', created_at TEXT NOT NULL);
            CREATE INDEX IF NOT EXISTS idx_bills_date ON bills(bill_date);
            CREATE INDEX IF NOT EXISTS idx_bills_cust ON bills(customer_id);
            CREATE INDEX IF NOT EXISTS idx_lines_bill ON bill_lines(bill_id);
            CREATE INDEX IF NOT EXISTS idx_lines_serial ON bill_lines(serial);
            CREATE INDEX IF NOT EXISTS idx_pay_cust ON payments(customer_id);
            CREATE INDEX IF NOT EXISTS idx_moves_item ON stock_moves(item_id);
            """
        )
        # databases made by an earlier version get the new columns
        for table, col, ddl in (
                ("items", "parent_id", "INTEGER REFERENCES items(id) ON DELETE SET NULL"),
                ("items", "parent_qty", "REAL NOT NULL DEFAULT 0"),
                ("customers", "opening_balance", "REAL NOT NULL DEFAULT 0"),
                ("customers", "last_reminded", "TEXT"),
                ("items", "barcode", "TEXT NOT NULL DEFAULT ''"),
                ("bill_lines", "cost", "REAL NOT NULL DEFAULT 0")):
            if col not in [r["name"] for r in con.execute(f"PRAGMA table_info({table})")]:
                con.execute(f"ALTER TABLE {table} ADD COLUMN {col} {ddl}")
        con.executescript(MORE_TABLES)
        if not meta_get(con, "name") and ENV_NAME:
            meta_set(con, "name", ENV_NAME)


init_db()


# ------------------------------------------------------------ owner auth
def owner_token() -> str:
    return hmac.new(OWNER_PASSWORD.encode(), b"elec-owner", hashlib.sha256).hexdigest()


def staff_token() -> str:
    return hmac.new(STAFF_PASSWORD.encode(), b"elec-staff", hashlib.sha256).hexdigest()


def get_role(owner: str | None = Cookie(default=None), staff: str | None = Cookie(default=None)) -> str:
    """'owner' or 'staff'; anyone else is logged out."""
    if owner and hmac.compare_digest(owner, owner_token()):
        return "owner"
    if STAFF_PASSWORD and staff and hmac.compare_digest(staff, staff_token()):
        return "staff"
    raise HTTPException(401, "Login required")


def require_owner(role: str = Depends(get_role)):
    if role != "owner":
        raise HTTPException(403, "Only the owner can do this")


OWN = [Depends(require_owner)]        # owner only
USER = [Depends(get_role)]            # owner or counter staff
_hits: dict[str, deque] = defaultdict(deque)


def rate_limit(key: str, ident: str, limit: int, window: int):
    q = _hits[f"{key}:{ident}"]
    t = time.time()
    while q and q[0] < t - window:
        q.popleft()
    if len(q) >= limit:
        raise HTTPException(429, "Too many attempts, please try again later")
    q.append(t)


def client_ip(request: Request) -> str:
    fwd = request.headers.get("x-forwarded-for")
    return fwd.split(",")[0].strip() if fwd else (request.client.host if request.client else "?")


# ----------------------------------------------------------------- helpers
def clean_text(v: str) -> str:
    return re.sub(r"\s+", " ", v or "").strip()


def normalize_phone(v: str) -> str:
    digits = re.sub(r"\D", "", v or "")
    if len(digits) == 12 and digits.startswith("91"):
        digits = digits[2:]
    if not re.fullmatch(r"[6-9]\d{9}", digits):
        raise ValueError("Enter a valid 10-digit mobile number")
    return digits


def clean_gstin(v: str) -> str:
    v = (v or "").strip().upper()
    if v and not GSTIN_RE.fullmatch(v):
        raise ValueError("GSTIN looks wrong (15 characters, like 27ABCDE1234F1Z5)")
    return v


def money(v: float) -> float:
    return r2(v)


def balance_sql(alias: str = "c") -> str:
    """What the customer owes: old balance + bills - payments - credit notes + refunds already paid out."""
    return (f"({alias}.opening_balance + COALESCE((SELECT SUM(total) FROM bills b WHERE b.customer_id={alias}.id AND b.status='ACTIVE'),0)"
            f" - COALESCE((SELECT SUM(amount) FROM payments p WHERE p.customer_id={alias}.id),0)"
            f" - COALESCE((SELECT SUM(total - refund) FROM credit_notes n WHERE n.customer_id={alias}.id),0))")


def supplier_balance_sql(alias: str = "s") -> str:
    """What we owe the supplier."""
    return (f"({alias}.opening_balance + COALESCE((SELECT SUM(total) FROM purchases p WHERE p.supplier_id={alias}.id AND p.status='ACTIVE'),0)"
            f" - COALESCE((SELECT SUM(amount) FROM supplier_payments x WHERE x.supplier_id={alias}.id),0))")


def item_view(r, role: str = "owner") -> dict:
    d = dict(r)
    d["active"] = bool(d["active"])
    d["low"] = d["stock"] <= d["low_stock"] and d["low_stock"] > 0
    d["out"] = d["stock"] <= 0
    if role != "owner":
        d["cost_price"] = 0                       # counter staff never see what the shop pays
    return d


def customer_view(r) -> dict:
    d = dict(r)
    d["balance"] = r2(d.get("balance") or 0)
    return d


def bill_number(bill_id: int) -> str:
    return f"INV-{bill_id:05d}"


def credit_number(note_id: int) -> str:
    return f"CN-{note_id:05d}"


def get_bill(con, bill_id: int, role: str = "owner") -> dict:
    b = con.execute("SELECT * FROM bills WHERE id=?", (bill_id,)).fetchone()
    if not b:
        raise HTTPException(404, "Bill not found")
    d = dict(b)
    d["number"] = bill_number(d["id"])
    d["balance"] = r2(d["total"] - d["paid"]) if d["status"] == "ACTIVE" else 0
    d["lines"] = [dict(x) for x in con.execute("SELECT * FROM bill_lines WHERE bill_id=? ORDER BY id", (bill_id,))]
    for ln in d["lines"]:      # how much of each line has already been returned
        r = con.execute("SELECT COALESCE(SUM(qty),0) q FROM credit_note_lines WHERE bill_line_id=?", (ln["id"],)).fetchone()
        ln["returned_qty"] = r3(r["q"])
        if role != "owner":
            ln["cost"] = 0
    d["credit_notes"] = [{"id": n["id"], "number": credit_number(n["id"]), "date": n["note_date"], "total": n["total"], "refund": n["refund"]}
                         for n in con.execute("SELECT * FROM credit_notes WHERE bill_id=? ORDER BY id", (bill_id,))]
    d["returned"] = r2(sum(n["total"] for n in d["credit_notes"]))
    return d


# ---------------------------------------------------------------- models
class LoginIn(BaseModel):
    password: str = Field(max_length=200)


class SettingsIn(BaseModel):
    name: str = Field(min_length=2, max_length=60)
    phone: str = Field(default="", max_length=20)
    address: str = Field(default="", max_length=200)
    gstin: str = Field(default="", max_length=15)
    footer: str = Field(default="", max_length=120)
    dues_text: str = Field(default="", max_length=400)
    public_catalog: bool = False

    @field_validator("name", "address", "footer")
    @classmethod
    def _clean(cls, v):
        return clean_text(v)

    @field_validator("phone")
    @classmethod
    def _phone(cls, v):
        v = clean_text(v)
        return normalize_phone(v) if v else ""

    @field_validator("gstin")
    @classmethod
    def _gstin(cls, v):
        return clean_gstin(v)


class ItemIn(BaseModel):
    name: str = Field(min_length=2, max_length=100)
    spec: str = Field(default="", max_length=80)
    brand: str = Field(default="", max_length=60)
    category: str = Field(default="", max_length=60)
    unit: Literal["pcs", "m", "coil", "box", "pack", "kg", "set", "pair", "roll"] = "pcs"
    sell_price: float = Field(ge=0, le=MAX_MONEY)
    cost_price: float = Field(default=0, ge=0, le=MAX_MONEY)
    gst_rate: float = 18
    hsn: str = Field(default="", max_length=10)
    warranty_months: int = Field(default=0, ge=0, le=120)
    low_stock: float = Field(default=0, ge=0, le=1_000_000)
    opening_stock: float = Field(default=0, ge=0, le=1_000_000)
    active: bool = True
    barcode: str = Field(default="", max_length=40)
    parent_id: int | None = None                       # this item is cut from a bigger pack (a coil -> metres)
    parent_qty: float = Field(default=0, ge=0, le=100_000)   # how many of THIS item one pack holds

    @field_validator("name", "spec", "brand", "category")
    @classmethod
    def _clean(cls, v):
        return clean_text(v)

    @field_validator("barcode")
    @classmethod
    def _barcode(cls, v):
        v = (v or "").strip()
        if v and not re.fullmatch(r"[A-Za-z0-9._/\-]{3,40}", v):
            raise ValueError("Barcode may contain only letters, digits and . _ - / (3 to 40 characters)")
        return v

    @field_validator("hsn")
    @classmethod
    def _hsn(cls, v):
        v = (v or "").strip()
        if v and not re.fullmatch(r"\d{4,8}", v):
            raise ValueError("HSN code should be 4 to 8 digits")
        return v

    @field_validator("gst_rate")
    @classmethod
    def _gst(cls, v):
        if v not in GST_RATES:
            raise ValueError("GST rate must be one of " + ", ".join(str(x) for x in GST_RATES))
        return v


class OpenPackIn(BaseModel):
    packs: int = Field(default=1, ge=1, le=1000)


class StockIn(BaseModel):
    qty: float = Field(ge=-1_000_000, le=1_000_000)
    reason: Literal["PURCHASE", "ADJUST"] = "PURCHASE"
    cost_price: float | None = Field(default=None, ge=0, le=MAX_MONEY)
    note: str = Field(default="", max_length=120)


class CustomerIn(BaseModel):
    name: str = Field(min_length=2, max_length=80)
    phone: str
    kind: Literal["retail", "electrician", "contractor", "business"] = "retail"
    address: str = Field(default="", max_length=200)
    gstin: str = Field(default="", max_length=15)
    notes: str = Field(default="", max_length=200)
    opening_balance: float = Field(default=0, ge=0, le=MAX_MONEY)   # what they already owed before you started

    @field_validator("name", "address", "notes")
    @classmethod
    def _clean(cls, v):
        return clean_text(v)

    @field_validator("phone")
    @classmethod
    def _phone(cls, v):
        return normalize_phone(v)

    @field_validator("gstin")
    @classmethod
    def _gstin(cls, v):
        return clean_gstin(v)


class LineIn(BaseModel):
    item_id: int
    qty: float = Field(gt=0, le=1_000_000)
    rate: float | None = Field(default=None, ge=0, le=MAX_MONEY)
    serial: str = Field(default="", max_length=100)

    @field_validator("serial")
    @classmethod
    def _serial(cls, v):
        return clean_text(v)


class BillIn(BaseModel):
    customer_id: int | None = None
    quote_id: int | None = None
    lines: list[LineIn] = Field(min_length=1, max_length=60)
    discount: float = Field(default=0, ge=0, le=MAX_MONEY)
    paid: float = Field(default=0, ge=0, le=MAX_MONEY)
    mode: Literal["CASH", "UPI", "CARD", "BANK", "CHEQUE"] = "CASH"
    note: str = Field(default="", max_length=200)

    @field_validator("note")
    @classmethod
    def _note(cls, v):
        return clean_text(v)


class CancelIn(BaseModel):
    reason: str = Field(default="", max_length=120)


class PaymentIn(BaseModel):
    amount: float = Field(gt=0, le=MAX_MONEY)
    mode: Literal["CASH", "UPI", "CARD", "BANK", "CHEQUE"] = "CASH"
    note: str = Field(default="", max_length=120)


# ---------------------------------------------------------------- auth api
@app.post("/api/owner/login")
def login(body: LoginIn, request: Request, response: Response):
    rate_limit("login", client_ip(request), limit=8, window=300)
    pw = body.password.encode("utf-8")
    is_owner = hmac.compare_digest(pw, OWNER_PASSWORD.encode("utf-8"))
    is_staff = bool(STAFF_PASSWORD) and hmac.compare_digest(pw, STAFF_PASSWORD.encode("utf-8"))
    if not (is_owner or is_staff):
        raise HTTPException(401, "Wrong password")
    name, token, other = ("owner", owner_token(), "staff") if is_owner else ("staff", staff_token(), "owner")
    response.set_cookie(name, token, httponly=True, samesite="lax", secure=request.url.scheme == "https", max_age=60 * 60 * 24 * 30)
    response.delete_cookie(other)
    return {"ok": True, "role": name}


@app.post("/api/owner/logout")
def logout(response: Response):
    response.delete_cookie("owner")
    response.delete_cookie("staff")
    return {"ok": True}


@app.get("/api/owner/me", dependencies=USER)
def me(role: str = Depends(get_role)):
    with db() as con:
        st = get_settings(con)
        if role != "owner":
            st = {k: st[k] for k in ("name", "phone", "address", "gstin", "footer")}
        return {"ok": True, "role": role, "settings": st, "units": UNITS, "gst_rates": GST_RATES, "modes": MODES,
                "today": today().isoformat(), "staff_enabled": bool(STAFF_PASSWORD), "telegram": bool(TELEGRAM_TOKEN and TELEGRAM_CHAT), "digest_hour": DIGEST_HOUR}


@app.get("/api/owner/settings", dependencies=OWN)
def settings_get():
    with db() as con:
        return get_settings(con)


@app.post("/api/owner/settings", dependencies=OWN)
def settings_set(body: SettingsIn):
    with db() as con:
        for k in ("name", "phone", "address", "gstin", "footer", "dues_text"):
            meta_set(con, k, getattr(body, k))
        meta_set(con, "public_catalog", "1" if body.public_catalog else "0")
        return get_settings(con)


# ------------------------------------------------------------------ items
@app.get("/api/items")
def items_list(q: str = "", low: bool = False, include_inactive: bool = False, role: str = Depends(get_role)):
    sql = "SELECT * FROM items WHERE 1=1"
    args: list = []
    if not include_inactive:
        sql += " AND active=1"
    if low:
        sql += " AND low_stock>0 AND stock<=low_stock"
    for word in clean_text(q).lower().split()[:5]:
        sql += " AND (lower(name||' '||spec||' '||brand||' '||category||' '||hsn||' '||barcode) LIKE ?)"
        args.append(f"%{word}%")
    sql += " ORDER BY category, name, spec LIMIT 5000"
    with db() as con:
        return [item_view(r, role) for r in con.execute(sql, args)]


def _dup_item_message(e: Exception, other: bool = False) -> str:
    if "barcode" in str(e):
        return "This barcode is already used by another item"
    return ("Another item with the same name, spec and brand already exists" if other
            else "This item (same name, spec and brand) already exists")


def check_parent(con, body: ItemIn, item_id: int | None = None) -> float:
    """Validate the 'cut from a bigger pack' link and return the pack size to store."""
    if body.parent_id is None:
        return 0.0
    if body.parent_qty <= 0:
        raise HTTPException(422, "Say how many units one pack contains (for example 90 for a 90 m coil)")
    if item_id is not None and body.parent_id == item_id:
        raise HTTPException(422, "An item cannot be cut from itself")
    p = con.execute("SELECT * FROM items WHERE id=?", (body.parent_id,)).fetchone()
    if not p:
        raise HTTPException(422, "The pack item was not found")
    if p["parent_id"] is not None:
        raise HTTPException(422, "That pack is itself cut from another item - choose the biggest pack")
    if item_id is not None and con.execute("SELECT 1 FROM items WHERE parent_id=?", (item_id,)).fetchone():
        raise HTTPException(422, "Other items are cut from this one, so it cannot be cut from another item")
    return r3(body.parent_qty)


def _insert_item(con, body: ItemIn) -> int:
    try:
        cur = con.execute(
            """INSERT INTO items(name,spec,brand,category,unit,sell_price,cost_price,gst_rate,hsn,warranty_months,
                                 low_stock,stock,active,created_at,parent_id,parent_qty,barcode)
               VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
            (body.name, body.spec, body.brand, body.category, body.unit, r2(body.sell_price), r2(body.cost_price),
             body.gst_rate, body.hsn, body.warranty_months, r3(body.low_stock), r3(body.opening_stock),
             1 if body.active else 0, now_iso(), body.parent_id, r3(body.parent_qty) if body.parent_id else 0, body.barcode))
    except sqlite3.IntegrityError as e:
        raise HTTPException(409, _dup_item_message(e))
    if body.opening_stock > 0:
        con.execute("INSERT INTO stock_moves(item_id,qty,reason,note,created_at) VALUES (?,?,?,?,?)",
                    (cur.lastrowid, r3(body.opening_stock), "OPENING", "Opening stock", now_iso()))
    return cur.lastrowid


@app.post("/api/items", status_code=201, dependencies=OWN)
def item_create(body: ItemIn):
    if body.unit in WHOLE_UNITS and body.opening_stock != int(body.opening_stock):
        raise HTTPException(422, f"Stock of an item sold in '{body.unit}' must be a whole number")
    with db() as con:
        check_parent(con, body)
        iid = _insert_item(con, body)
        return item_view(con.execute("SELECT * FROM items WHERE id=?", (iid,)).fetchone())


@app.post("/api/items/load-sample", dependencies=OWN)
def items_sample():
    """Fill an empty shop with common electrical and automation items. Prices and GST are samples."""
    with db() as con:
        if con.execute("SELECT 1 FROM items LIMIT 1").fetchone():
            raise HTTPException(409, "The shop already has items - sample items are only for an empty shop")
        rows = json.loads((BASE / "seed_items.json").read_text(encoding="utf-8"))
        for s in sorted(rows, key=lambda r: "pack" in r):      # whole packs first, so the cut-up items can point at them
            parent_id, per = None, 0
            if "pack" in s:
                p = con.execute("SELECT id FROM items WHERE lower(name)=? AND lower(spec)=? AND lower(brand)=?",
                                (s["name"].lower(), s["pack"]["spec"].lower(), s["brand"].lower())).fetchone()
                parent_id, per = (p["id"], s["pack"]["per"]) if p else (None, 0)
            _insert_item(con, ItemIn(name=s["name"], spec=s["spec"], brand=s["brand"], category=s["category"],
                                     unit=s["unit"], sell_price=s["sell"], cost_price=s["cost"], gst_rate=s["gst"],
                                     hsn=s["hsn"], warranty_months=s["warranty"], low_stock=s["low"],
                                     opening_stock=s["stock"], parent_id=parent_id, parent_qty=per))
        return {"added": len(rows)}


@app.patch("/api/items/{item_id}", dependencies=OWN)
def item_update(item_id: int, body: ItemIn):
    with db() as con:
        cur = con.execute("SELECT * FROM items WHERE id=?", (item_id,)).fetchone()
        if not cur:
            raise HTTPException(404, "Item not found")
        pq = check_parent(con, body, item_id)
        try:
            con.execute(
                """UPDATE items SET name=?,spec=?,brand=?,category=?,unit=?,sell_price=?,cost_price=?,gst_rate=?,hsn=?,
                          warranty_months=?,low_stock=?,active=?,parent_id=?,parent_qty=?,barcode=? WHERE id=?""",
                (body.name, body.spec, body.brand, body.category, body.unit, r2(body.sell_price), r2(body.cost_price),
                 body.gst_rate, body.hsn, body.warranty_months, r3(body.low_stock), 1 if body.active else 0,
                 body.parent_id, pq, body.barcode, item_id))
        except sqlite3.IntegrityError as e:
            raise HTTPException(409, _dup_item_message(e, other=True))
        return item_view(con.execute("SELECT * FROM items WHERE id=?", (item_id,)).fetchone())


@app.delete("/api/items/{item_id}", dependencies=OWN)
def item_delete(item_id: int):
    with db() as con:
        if not con.execute("SELECT 1 FROM items WHERE id=?", (item_id,)).fetchone():
            raise HTTPException(404, "Item not found")
        for table in ("bill_lines", "purchase_lines", "quote_lines"):
            if con.execute(f"SELECT 1 FROM {table} WHERE item_id=? LIMIT 1", (item_id,)).fetchone():
                raise HTTPException(409, "This item is used in bills, purchases or quotations, so it cannot be deleted. Mark it inactive instead.")
        con.execute("DELETE FROM items WHERE id=?", (item_id,))
        return {"ok": True}


@app.post("/api/items/{item_id}/stock", dependencies=OWN)
def item_stock(item_id: int, body: StockIn):
    if body.qty == 0:
        raise HTTPException(422, "Quantity cannot be zero")
    if body.reason == "PURCHASE" and body.qty < 0:
        raise HTTPException(422, "A purchase must be a positive quantity. Use 'Correction' to reduce stock.")
    with db() as con:
        con.execute("BEGIN IMMEDIATE")
        it = con.execute("SELECT * FROM items WHERE id=?", (item_id,)).fetchone()
        if not it:
            raise HTTPException(404, "Item not found")
        if it["unit"] in WHOLE_UNITS and body.qty != int(body.qty):
            raise HTTPException(422, f"Items sold in '{it['unit']}' use whole numbers")
        new = r3(it["stock"] + body.qty)
        if new < 0:
            raise HTTPException(409, f"Only {it['stock']:g} {it['unit']} in stock, cannot remove {abs(body.qty):g}")
        con.execute("UPDATE items SET stock=? WHERE id=?", (new, item_id))
        if body.reason == "PURCHASE" and body.cost_price is not None:
            con.execute("UPDATE items SET cost_price=? WHERE id=?", (r2(body.cost_price), item_id))
        con.execute("INSERT INTO stock_moves(item_id,qty,reason,note,created_at) VALUES (?,?,?,?,?)",
                    (item_id, r3(body.qty), body.reason, clean_text(body.note), now_iso()))
        return item_view(con.execute("SELECT * FROM items WHERE id=?", (item_id,)).fetchone())


@app.post("/api/items/{item_id}/open", dependencies=OWN)
def item_open_pack(item_id: int, body: OpenPackIn):
    """Cut open whole packs: 1 coil of wire becomes 90 metres of wire."""
    with db() as con:
        con.execute("BEGIN IMMEDIATE")
        child = con.execute("SELECT * FROM items WHERE id=?", (item_id,)).fetchone()
        if not child:
            raise HTTPException(404, "Item not found")
        if child["parent_id"] is None or child["parent_qty"] <= 0:
            raise HTTPException(409, "This item is not linked to a bigger pack. Edit the item to link it.")
        parent = con.execute("SELECT * FROM items WHERE id=?", (child["parent_id"],)).fetchone()
        if r3(parent["stock"]) < body.packs:
            raise HTTPException(409, f"Only {parent['stock']:g} {parent['unit']} of {parent['name']} {parent['spec']} left to open".replace("  ", " "))
        added = r3(body.packs * child["parent_qty"])
        new_cost = child["cost_price"]
        if parent["cost_price"] > 0:           # cost of a metre = cost of a coil / metres in it, averaged with what is there
            per = parent["cost_price"] / child["parent_qty"]
            new_cost = round((child["stock"] * child["cost_price"] + added * per) / (child["stock"] + added), 4) if child["stock"] > 0 and child["cost_price"] > 0 else round(per, 4)
        con.execute("UPDATE items SET stock=? WHERE id=?", (r3(parent["stock"] - body.packs), parent["id"]))
        con.execute("UPDATE items SET stock=?, cost_price=? WHERE id=?", (r3(child["stock"] + added), new_cost, item_id))
        label = " ".join(x for x in (child["name"], child["spec"]) if x)
        con.execute("INSERT INTO stock_moves(item_id,qty,reason,ref,note,created_at) VALUES (?,?,?,?,?,?)",
                    (parent["id"], -body.packs, "OPEN", label, "Pack opened", now_iso()))
        con.execute("INSERT INTO stock_moves(item_id,qty,reason,ref,note,created_at) VALUES (?,?,?,?,?,?)",
                    (item_id, added, "OPEN", label, f"From {body.packs} {parent['unit']}", now_iso()))
        return {"item": item_view(con.execute("SELECT * FROM items WHERE id=?", (item_id,)).fetchone()),
                "parent": item_view(con.execute("SELECT * FROM items WHERE id=?", (parent["id"],)).fetchone())}


@app.get("/api/items/{item_id}/moves", dependencies=OWN)
def item_moves(item_id: int):
    with db() as con:
        return [dict(r) for r in con.execute(
            "SELECT * FROM stock_moves WHERE item_id=? ORDER BY id DESC LIMIT 100", (item_id,))]


# -------------------------------------------------------------- customers
@app.get("/api/customers", dependencies=USER)
def customers_list(q: str = "", owing: bool = False):
    sql = f"SELECT c.*, {balance_sql()} AS balance, (SELECT MAX(bill_date) FROM bills b WHERE b.customer_id=c.id AND b.status='ACTIVE') AS last_bill FROM customers c WHERE 1=1"
    args: list = []
    for word in clean_text(q).lower().split()[:4]:
        sql += " AND lower(c.name||' '||c.phone||' '||c.kind) LIKE ?"
        args.append(f"%{word}%")
    sql += " ORDER BY c.name LIMIT 2000"
    with db() as con:
        rows = [customer_view(r) for r in con.execute(sql, args)]
    if owing:
        rows = sorted((r for r in rows if r["balance"] > 0.004), key=lambda r: -r["balance"])
    return rows


@app.post("/api/customers", status_code=201)
def customer_create(body: CustomerIn, role: str = Depends(get_role)):
    with db() as con:
        try:
            cur = con.execute("INSERT INTO customers(name,phone,kind,address,gstin,notes,created_at,opening_balance) VALUES (?,?,?,?,?,?,?,?)",
                              (body.name, body.phone, body.kind, body.address, body.gstin, body.notes, now_iso(), r2(body.opening_balance) if role == "owner" else 0))
        except sqlite3.IntegrityError:
            raise HTTPException(409, "A customer with this mobile number already exists")
        r = con.execute(f"SELECT c.*, {balance_sql()} AS balance FROM customers c WHERE id=?", (cur.lastrowid,)).fetchone()
        return customer_view(r)


@app.get("/api/customers/{cid}", dependencies=USER)
def customer_get(cid: int):
    with db() as con:
        r = con.execute(f"SELECT c.*, {balance_sql()} AS balance FROM customers c WHERE id=?", (cid,)).fetchone()
        if not r:
            raise HTTPException(404, "Customer not found")
        entries = []
        for b in con.execute("SELECT id,bill_date,total,status,created_at FROM bills WHERE customer_id=?", (cid,)):
            entries.append({"type": "BILL", "id": b["id"], "date": b["bill_date"], "at": b["created_at"],
                            "label": bill_number(b["id"]) + (" (cancelled)" if b["status"] != "ACTIVE" else ""),
                            "amount": b["total"] if b["status"] == "ACTIVE" else 0, "cancelled": b["status"] != "ACTIVE"})
        for p in con.execute("SELECT * FROM payments WHERE customer_id=?", (cid,)):
            entries.append({"type": "PAYMENT", "id": p["id"], "date": p["paid_on"], "at": p["created_at"],
                            "label": f"Received ({p['mode'].title()})" + (f" - {p['note']}" if p["note"] else ""),
                            "amount": -p["amount"], "cancelled": False})
        for n in con.execute("SELECT * FROM credit_notes WHERE customer_id=?", (cid,)):
            entries.append({"type": "CREDIT", "id": n["id"], "date": n["note_date"], "at": n["created_at"],
                            "label": f"Return {credit_number(n['id'])}", "amount": -n["total"], "cancelled": False})
            if n["refund"]:
                entries.append({"type": "REFUND", "id": n["id"], "date": n["note_date"], "at": n["created_at"],
                                "label": f"Refund paid back ({credit_number(n['id'])})", "amount": n["refund"], "cancelled": False})
        if r["opening_balance"]:
            entries.append({"type": "OPENING", "id": 0, "date": r["created_at"][:10], "at": r["created_at"],
                            "label": "Old balance (before this app)", "amount": r["opening_balance"], "cancelled": False})
        entries.sort(key=lambda e: (e["at"], e["id"]), reverse=True)
        return {"customer": customer_view(r), "ledger": entries[:200]}


@app.patch("/api/customers/{cid}", dependencies=OWN)
def customer_update(cid: int, body: CustomerIn):
    with db() as con:
        if not con.execute("SELECT 1 FROM customers WHERE id=?", (cid,)).fetchone():
            raise HTTPException(404, "Customer not found")
        try:
            con.execute("UPDATE customers SET name=?,phone=?,kind=?,address=?,gstin=?,notes=?,opening_balance=? WHERE id=?",
                        (body.name, body.phone, body.kind, body.address, body.gstin, body.notes, r2(body.opening_balance), cid))
        except sqlite3.IntegrityError:
            raise HTTPException(409, "Another customer already has this mobile number")
        r = con.execute(f"SELECT c.*, {balance_sql()} AS balance FROM customers c WHERE id=?", (cid,)).fetchone()
        return customer_view(r)


@app.delete("/api/customers/{cid}", dependencies=OWN)
def customer_delete(cid: int):
    with db() as con:
        cu = con.execute("SELECT * FROM customers WHERE id=?", (cid,)).fetchone()
        if not cu:
            raise HTTPException(404, "Customer not found")
        if (cu["opening_balance"] or any(con.execute(f"SELECT 1 FROM {t} WHERE customer_id=? LIMIT 1", (cid,)).fetchone()
                                         for t in ("bills", "payments", "credit_notes", "quotes"))):
            raise HTTPException(409, "This customer has bills, payments, returns, quotations or an old balance, so the record must be kept")
        con.execute("DELETE FROM customers WHERE id=?", (cid,))
        return {"ok": True}


@app.post("/api/customers/{cid}/payments", status_code=201, dependencies=USER)
def customer_payment(cid: int, body: PaymentIn):
    with db() as con:
        con.execute("BEGIN IMMEDIATE")
        r = con.execute(f"SELECT c.*, {balance_sql()} AS balance FROM customers c WHERE id=?", (cid,)).fetchone()
        if not r:
            raise HTTPException(404, "Customer not found")
        owed = r2(r["balance"])
        if owed <= 0:
            raise HTTPException(409, "This customer has nothing pending")
        if r2(body.amount) > owed:
            raise HTTPException(409, f"This customer only owes {owed:g}. Check the amount.")
        con.execute("INSERT INTO payments(customer_id,bill_id,amount,mode,note,paid_on,created_at) VALUES (?,?,?,?,?,?,?)",
                    (cid, None, r2(body.amount), body.mode, clean_text(body.note), today().isoformat(), now_iso()))
        return {"ok": True, "balance": r2(owed - body.amount)}


@app.post("/api/customers/{cid}/reminded", dependencies=OWN)
def customer_reminded(cid: int):
    """The owner tapped the WhatsApp reminder: remember it so the queue moves on to the next person."""
    with db() as con:
        if not con.execute("SELECT 1 FROM customers WHERE id=?", (cid,)).fetchone():
            raise HTTPException(404, "Customer not found")
        con.execute("UPDATE customers SET last_reminded=? WHERE id=?", (today().isoformat(), cid))
        return {"ok": True}


class PriceIn(BaseModel):
    price: float = Field(ge=0, le=MAX_MONEY)


@app.get("/api/customers/{cid}/prices", dependencies=USER)
def customer_prices(cid: int):
    with db() as con:
        return [dict(r) for r in con.execute("SELECT item_id, price FROM customer_prices WHERE customer_id=?", (cid,))]


@app.put("/api/customers/{cid}/prices/{item_id}", dependencies=OWN)
def customer_price_set(cid: int, item_id: int, body: PriceIn):
    with db() as con:
        if not con.execute("SELECT 1 FROM customers WHERE id=?", (cid,)).fetchone():
            raise HTTPException(404, "Customer not found")
        if not con.execute("SELECT 1 FROM items WHERE id=?", (item_id,)).fetchone():
            raise HTTPException(404, "Item not found")
        con.execute("INSERT OR REPLACE INTO customer_prices(customer_id,item_id,price) VALUES (?,?,?)", (cid, item_id, r2(body.price)))
        return {"ok": True}


@app.delete("/api/customers/{cid}/prices/{item_id}", dependencies=OWN)
def customer_price_clear(cid: int, item_id: int):
    with db() as con:
        con.execute("DELETE FROM customer_prices WHERE customer_id=? AND item_id=?", (cid, item_id))
        return {"ok": True}


# ------------------------------------------------------------------ bills
def load_items(con, lines):
    """Find every item on a document. Returns ({id: row}, {id: total qty}) and checks the basics."""
    need: dict[int, float] = defaultdict(float)
    items: dict[int, sqlite3.Row] = {}
    for ln in lines:
        it = items.get(ln.item_id) or con.execute("SELECT * FROM items WHERE id=?", (ln.item_id,)).fetchone()
        if not it:
            raise HTTPException(404, f"Item {ln.item_id} not found")
        if not it["active"]:
            raise HTTPException(409, f"{it['name']} is marked inactive")
        if it["unit"] in WHOLE_UNITS and ln.qty != int(ln.qty):
            raise HTTPException(422, f"{it['name']} is sold in '{it['unit']}' - use a whole number")
        items[ln.item_id] = it
        need[ln.item_id] += ln.qty
    return items, need


def price_lines(items, lines, discount: float, special: dict | None = None):
    """Work out line amounts, the discount share and the GST inside each line. Prices include GST."""
    special = special or {}
    out = []
    for ln in lines:
        it = items[ln.item_id]
        rate = r2(ln.rate if ln.rate is not None else special.get(ln.item_id, it["sell_price"]))
        out.append({"it": it, "qty": r3(ln.qty), "rate": rate, "serial": getattr(ln, "serial", ""), "total": r2(ln.qty * rate)})
    subtotal = r2(sum(x["total"] for x in out))
    discount = r2(discount)
    if discount > subtotal:
        raise HTTPException(422, "Discount is more than the bill amount")
    given = 0.0
    for i, x in enumerate(out):        # spread the discount so GST is worked out on what the customer really pays
        share = r2(discount - given) if i == len(out) - 1 else r2(discount * x["total"] / subtotal) if subtotal else 0
        given = r2(given + share)
        net = r2(x["total"] - share)
        x["taxable"] = r2(net / (1 + x["it"]["gst_rate"] / 100))
        x["gst"] = r2(net - x["taxable"])
    return out, {"subtotal": subtotal, "discount": discount, "total": r2(subtotal - discount),
                 "taxable": r2(sum(x["taxable"] for x in out)), "gst": r2(sum(x["gst"] for x in out))}


@app.post("/api/bills", status_code=201)
def bill_create(body: BillIn, role: str = Depends(get_role)):
    with db() as con:
        con.execute("BEGIN IMMEDIATE")                        # one bill at a time, so stock cannot be sold twice
        cust = None
        if body.customer_id is not None:
            cust = con.execute("SELECT * FROM customers WHERE id=?", (body.customer_id,)).fetchone()
            if not cust:
                raise HTTPException(404, "Customer not found")
        quote = None
        if body.quote_id is not None:
            quote = con.execute("SELECT * FROM quotes WHERE id=?", (body.quote_id,)).fetchone()
            if not quote:
                raise HTTPException(404, "Quotation not found")
            if quote["status"] != "OPEN":
                raise HTTPException(409, "This quotation is already used or cancelled")

        items, need = load_items(con, body.lines)
        for iid, q in need.items():
            if r3(q) > r3(items[iid]["stock"]):
                it = items[iid]
                label = " ".join(x for x in (it["name"], it["spec"]) if x)
                raise HTTPException(409, f"Only {it['stock']:g} {it['unit']} of {label} in stock")
        special = ({r["item_id"]: r["price"] for r in con.execute("SELECT item_id, price FROM customer_prices WHERE customer_id=?", (cust["id"],))}
                   if cust else {})
        lines, t = price_lines(items, body.lines, body.discount, special)
        total = t["total"]
        paid = r2(body.paid)
        if cust is None and paid != total:
            raise HTTPException(422, "A walk-in sale must be paid in full. Choose a customer to put the rest on credit.")
        if paid > total:
            raise HTTPException(422, "Paid amount is more than the bill total")

        d = today()
        cur = con.execute(
            """INSERT INTO bills(customer_id,customer_name,customer_phone,customer_gstin,customer_address,bill_date,
                                 subtotal,discount,total,taxable,gst,paid,mode,note,created_at)
               VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
            (cust["id"] if cust else None, cust["name"] if cust else "", cust["phone"] if cust else "",
             cust["gstin"] if cust else "", cust["address"] if cust else "", d.isoformat(), t["subtotal"], t["discount"], total,
             t["taxable"], t["gst"], paid, body.mode, body.note, now_iso()))
        bid = cur.lastrowid
        for x in lines:
            it = x["it"]
            wu = add_months(d, it["warranty_months"]).isoformat() if it["warranty_months"] else None
            con.execute(
                """INSERT INTO bill_lines(bill_id,item_id,name,spec,brand,unit,qty,rate,gst_rate,hsn,line_total,taxable,gst,
                                          serial,warranty_until,cost) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (bid, it["id"], it["name"], it["spec"], it["brand"], it["unit"], x["qty"], x["rate"], it["gst_rate"],
                 it["hsn"], x["total"], x["taxable"], x["gst"], x["serial"], wu, it["cost_price"]))
        for iid, q in need.items():
            con.execute("UPDATE items SET stock=? WHERE id=?", (r3(items[iid]["stock"] - q), iid))
            con.execute("INSERT INTO stock_moves(item_id,qty,reason,ref,created_at) VALUES (?,?,?,?,?)",
                        (iid, -r3(q), "SALE", bill_number(bid), now_iso()))
        if cust and paid > 0:
            con.execute("INSERT INTO payments(customer_id,bill_id,amount,mode,note,paid_on,created_at) VALUES (?,?,?,?,?,?,?)",
                        (cust["id"], bid, paid, body.mode, "At billing", d.isoformat(), now_iso()))
        if quote:
            con.execute("UPDATE quotes SET status='CONVERTED', bill_id=? WHERE id=?", (bid, quote["id"]))
        return get_bill(con, bid, role)


@app.get("/api/bills", dependencies=USER)
def bills_list(date_from: str = "", date_to: str = "", q: str = "", customer_id: int | None = None, limit: int = 200):
    sql = "SELECT *, (SELECT COALESCE(SUM(total),0) FROM credit_notes n WHERE n.bill_id=bills.id) AS returned FROM bills WHERE 1=1"
    args: list = []
    for col, val, op in (("bill_date", date_from, ">="), ("bill_date", date_to, "<=")):
        if val:
            try:
                date.fromisoformat(val)
            except ValueError:
                raise HTTPException(422, "Dates must look like 2026-12-31")
            sql += f" AND {col} {op} ?"
            args.append(val)
    if customer_id is not None:
        sql += " AND customer_id=?"
        args.append(customer_id)
    for word in clean_text(q).lower().split()[:4]:
        sql += " AND (lower(customer_name||' '||customer_phone) LIKE ? OR ('inv-'||substr('00000'||id,-5)) LIKE ?)"
        args += [f"%{word}%", f"%{word}%"]
    sql += " ORDER BY id DESC LIMIT ?"
    args.append(max(1, min(limit, 500)))
    with db() as con:
        out = []
        for r in con.execute(sql, args):
            d = dict(r)
            d["number"] = bill_number(d["id"])
            d["balance"] = r2(d["total"] - d["paid"]) if d["status"] == "ACTIVE" else 0
            out.append(d)
        return out


@app.get("/api/bills/{bill_id}")
def bill_get(bill_id: int, role: str = Depends(get_role)):
    with db() as con:
        b = get_bill(con, bill_id, role)
        b["shop"] = get_settings(con)
        return b


@app.post("/api/bills/{bill_id}/cancel", dependencies=OWN)
def bill_cancel(bill_id: int, body: CancelIn):
    with db() as con:
        con.execute("BEGIN IMMEDIATE")
        b = get_bill(con, bill_id)
        if b["status"] != "ACTIVE":
            raise HTTPException(409, "This bill is already cancelled")
        if b["credit_notes"]:
            raise HTTPException(409, "Items were already returned on this bill, so it cannot be cancelled. Return the remaining items instead.")
        for ln in b["lines"]:
            con.execute("UPDATE items SET stock=round(stock+?,3) WHERE id=?", (ln["qty"], ln["item_id"]))
            con.execute("INSERT INTO stock_moves(item_id,qty,reason,ref,note,created_at) VALUES (?,?,?,?,?,?)",
                        (ln["item_id"], ln["qty"], "CANCEL", b["number"], "Bill cancelled", now_iso()))
        con.execute("UPDATE bills SET status='CANCELLED', cancelled_at=?, cancel_reason=? WHERE id=?",
                    (now_iso(), clean_text(body.reason), bill_id))
        return get_bill(con, bill_id)


# ------------------------------------------------------- returns / credit notes
class ReturnLineIn(BaseModel):
    bill_line_id: int
    qty: float = Field(gt=0, le=1_000_000)


class ReturnIn(BaseModel):
    lines: list[ReturnLineIn] = Field(min_length=1, max_length=60)
    refund: float = Field(default=0, ge=0, le=MAX_MONEY)       # cash/UPI given back now
    refund_all: bool = False                                   # give back the full value of the returned items
    mode: Literal["CASH", "UPI", "CARD", "BANK", "CHEQUE"] = "CASH"
    reason: str = Field(default="", max_length=120)
    restock: bool = True                                       # goods are back on the shelf in good condition

    @field_validator("reason")
    @classmethod
    def _reason(cls, v):
        return clean_text(v)


def get_credit_note(con, note_id: int) -> dict:
    n = con.execute("SELECT * FROM credit_notes WHERE id=?", (note_id,)).fetchone()
    if not n:
        raise HTTPException(404, "Credit note not found")
    d = dict(n)
    d["number"] = credit_number(d["id"])
    d["bill_number"] = bill_number(d["bill_id"])
    d["lines"] = [dict(x) for x in con.execute("SELECT * FROM credit_note_lines WHERE note_id=? ORDER BY id", (note_id,))]
    d["shop"] = get_settings(con)
    return d


@app.post("/api/bills/{bill_id}/returns", status_code=201, dependencies=OWN)
def bill_return(bill_id: int, body: ReturnIn):
    """Customer brings items back: a credit note lowers what they owe (or is refunded), and stock can go back on the shelf."""
    with db() as con:
        con.execute("BEGIN IMMEDIATE")
        b = get_bill(con, bill_id)
        if b["status"] != "ACTIVE":
            raise HTTPException(409, "This bill is cancelled")
        by_line = {ln["id"]: ln for ln in b["lines"]}
        want: dict[int, float] = defaultdict(float)
        for rl in body.lines:
            if rl.bill_line_id not in by_line:
                raise HTTPException(422, "One of the items is not on this bill")
            want[rl.bill_line_id] += rl.qty
        parts, total, taxable, gst = [], 0.0, 0.0, 0.0
        for lid, q in want.items():
            ln, q = by_line[lid], r3(want[lid])
            left = r3(ln["qty"] - ln["returned_qty"])
            if q > left:
                raise HTTPException(409, f"Only {left:g} {ln['unit']} of {ln['name']} can still be returned")
            if ln["unit"] in WHOLE_UNITS and q != int(q):
                raise HTTPException(422, f"{ln['name']} is sold in '{ln['unit']}' - use a whole number")
            prior = con.execute("SELECT COALESCE(SUM(line_total),0) a, COALESCE(SUM(taxable),0) t, COALESCE(SUM(gst),0) g "
                                "FROM credit_note_lines WHERE bill_line_id=?", (lid,)).fetchone()
            net_line = r2(ln["taxable"] + ln["gst"])
            if q == left:                                  # the last piece takes whatever is left, so the totals match exactly
                amt, tx, gs = r2(net_line - prior["a"]), r2(ln["taxable"] - prior["t"]), r2(ln["gst"] - prior["g"])
            else:
                amt = r2(net_line * q / ln["qty"])
                tx = r2(ln["taxable"] * amt / net_line) if net_line else 0
                gs = r2(amt - tx)
            parts.append((ln, q, amt, tx, gs))
            total, taxable, gst = r2(total + amt), r2(taxable + tx), r2(gst + gs)
        refund = total if body.refund_all else r2(body.refund)
        if b["customer_id"] is None and refund != total:
            raise HTTPException(422, "A walk-in return is refunded in full. The refund must equal " + f"{total:g}.")
        if refund > total:
            raise HTTPException(422, "The refund is more than the value of the returned items")
        d = today()
        cur = con.execute(
            """INSERT INTO credit_notes(bill_id,customer_id,customer_name,customer_phone,customer_gstin,note_date,total,taxable,gst,
                                        refund,mode,reason,created_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)""",
            (bill_id, b["customer_id"], b["customer_name"], b["customer_phone"], b["customer_gstin"], d.isoformat(), total,
             taxable, gst, refund, body.mode, body.reason, now_iso()))
        nid = cur.lastrowid
        for ln, q, amt, tx, gs in parts:
            con.execute(
                """INSERT INTO credit_note_lines(note_id,bill_line_id,item_id,name,spec,brand,unit,qty,gst_rate,hsn,line_total,
                                                 taxable,gst,cost,restock) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (nid, ln["id"], ln["item_id"], ln["name"], ln["spec"], ln["brand"], ln["unit"], q, ln["gst_rate"], ln["hsn"],
                 amt, tx, gs, ln["cost"], 1 if body.restock else 0))
            if body.restock:
                con.execute("UPDATE items SET stock=round(stock+?,3) WHERE id=?", (q, ln["item_id"]))
                con.execute("INSERT INTO stock_moves(item_id,qty,reason,ref,note,created_at) VALUES (?,?,?,?,?,?)",
                            (ln["item_id"], q, "RETURN", credit_number(nid), "Customer return", now_iso()))
        return get_credit_note(con, nid)


@app.get("/api/credit-notes/{note_id}", dependencies=USER)
def credit_note_get(note_id: int):
    with db() as con:
        return get_credit_note(con, note_id)


# --------------------------------------------------------------- warranty
@app.get("/api/warranty", dependencies=USER)
def warranty_search(q: str = ""):
    q = clean_text(q)
    if len(q) < 3:
        raise HTTPException(422, "Type at least 3 characters: a serial number, a phone number or a name")
    like = f"%{q.lower()}%"
    t = today()
    with db() as con:
        rows = con.execute(
            """SELECT l.*, b.bill_date, b.customer_name, b.customer_phone, b.id AS bid FROM bill_lines l
               JOIN bills b ON b.id=l.bill_id
               WHERE b.status='ACTIVE' AND l.warranty_until IS NOT NULL
                 AND l.qty - COALESCE((SELECT SUM(r.qty) FROM credit_note_lines r WHERE r.bill_line_id=l.id),0) > 0.0005
                 AND (lower(l.serial) LIKE ? OR b.customer_phone LIKE ? OR lower(b.customer_name) LIKE ?
                      OR lower(l.name||' '||l.spec) LIKE ?)
               ORDER BY b.id DESC LIMIT 60""", (like, like, like, like)).fetchall()
    out = []
    for r in rows:
        d = dict(r)
        left = (date.fromisoformat(d["warranty_until"]) - t).days
        d.update({"number": bill_number(d["bid"]), "days_left": left, "in_warranty": left >= 0})
        out.append(d)
    return out


# ---------------------------------------------------------------- summary
@app.get("/api/summary", dependencies=OWN)
def summary():
    t = today()
    month_start = t.replace(day=1).isoformat()
    with db() as con:
        def one(sql, *a):
            return con.execute(sql, a).fetchone()

        s_today = one("SELECT COUNT(*) n, COALESCE(SUM(total),0) t FROM bills WHERE status='ACTIVE' AND bill_date=?", t.isoformat())
        s_month = one("SELECT COUNT(*) n, COALESCE(SUM(total),0) t, COALESCE(SUM(gst),0) g FROM bills WHERE status='ACTIVE' AND bill_date>=?", month_start)
        r_today = one("SELECT COALESCE(SUM(total),0) v, COALESCE(SUM(gst),0) g FROM credit_notes WHERE note_date=?", t.isoformat())
        r_month = one("SELECT COALESCE(SUM(total),0) v, COALESCE(SUM(gst),0) g FROM credit_notes WHERE note_date>=?", month_start)

        def collected(frm):         # money in (customer payments + walk-in sales) minus refunds paid out
            a = one("SELECT COALESCE(SUM(amount),0) v FROM payments WHERE paid_on>=?", frm)["v"]
            w = one("SELECT COALESCE(SUM(paid),0) v FROM bills WHERE status='ACTIVE' AND customer_id IS NULL AND bill_date>=?", frm)["v"]
            f = one("SELECT COALESCE(SUM(refund),0) v FROM credit_notes WHERE note_date>=?", frm)["v"]
            return r2(a + w - f)

        dues = [customer_view(r) for r in con.execute(f"SELECT c.*, {balance_sql()} AS balance FROM customers c")]
        dues = sorted((d for d in dues if d["balance"] > 0.004), key=lambda d: -d["balance"])
        owed_sup = [dict(r) for r in con.execute(f"SELECT s.id, s.name, s.phone, {supplier_balance_sql()} AS balance FROM suppliers s")]
        owed_sup = sorted((x for x in owed_sup if x["balance"] > 0.004), key=lambda x: -x["balance"])
        low = [item_view(r) for r in con.execute(
            "SELECT * FROM items WHERE active=1 AND low_stock>0 AND stock<=low_stock ORDER BY (stock/low_stock) LIMIT 50")]
        sv = one("SELECT COALESCE(SUM(stock*cost_price),0) v, COUNT(*) n FROM items WHERE active=1")
        return {
            "today": t.isoformat(),
            "sales_today": r2(s_today["t"] - r_today["v"]), "bills_today": s_today["n"], "returns_today": r2(r_today["v"]),
            "collected_today": collected(t.isoformat()),
            "sales_month": r2(s_month["t"] - r_month["v"]), "bills_month": s_month["n"], "returns_month": r2(r_month["v"]),
            "gst_month": r2(s_month["g"] - r_month["g"]), "collected_month": collected(month_start),
            "outstanding": r2(sum(d["balance"] for d in dues)), "owing_count": len(dues), "dues": dues[:10],
            "payable": r2(sum(x["balance"] for x in owed_sup)), "payable_count": len(owed_sup), "payable_top": owed_sup[:5],
            "low_count": len(low), "low": low[:10],
            "stock_value": r2(sv["v"]), "item_count": sv["n"],
        }


# ----------------------------------------------------------------- upload
# Owners bring their existing list as Excel (.xlsx) or CSV. Every upload is checked first (preview) and
# nothing is saved until the owner presses Import; rows with problems are listed and skipped.
def _key(h: str) -> str:
    return re.sub(r"[^a-z0-9]", "", str(h).lower())


ITEM_COLS = {
    "name": ["name", "item", "itemname", "product", "productname", "description"],
    "spec": ["spec", "size", "specification", "variant", "model"],
    "brand": ["brand", "make", "company"],
    "category": ["category", "group"],
    "unit": ["unit", "uom", "soldby", "sellby"],
    "sell_price": ["sellprice", "sellingprice", "sellingpricewithgst", "price", "mrp", "rate", "salesprice"],
    "cost_price": ["costprice", "buyingprice", "purchaseprice", "cost", "buyprice"],
    "gst_rate": ["gst", "gstrate", "gstpercent", "tax", "taxrate"],
    "hsn": ["hsn", "hsncode", "sac"],
    "warranty_months": ["warranty", "warrantymonths", "warrantyinmonths"],
    "low_stock": ["lowstock", "lowstockalert", "minstock", "minimumstock", "reorderlevel", "alertat"],
    "stock": ["stock", "stocknow", "openingstock", "qty", "quantity", "currentstock", "onhand"],
    "barcode": ["barcode", "ean", "upc", "itemcode", "code", "sku"],
}
CUSTOMER_COLS = {
    "name": ["name", "customer", "customername", "party", "partyname"],
    "phone": ["phone", "mobile", "mobileno", "mobilenumber", "phonenumber", "contact"],
    "kind": ["type", "kind", "customertype", "category"],
    "address": ["address", "location", "city"],
    "gstin": ["gstin", "gstno", "gstnumber"],
    "notes": ["notes", "note", "remarks"],
    "opening_balance": ["oldbalance", "openingbalance", "balance", "dues", "due", "outstanding", "pending", "amountdue"],
}
UNIT_ALIASES = {"pc": "pcs", "piece": "pcs", "pieces": "pcs", "nos": "pcs", "no": "pcs", "number": "pcs", "each": "pcs",
                "mtr": "m", "mtrs": "m", "meter": "m", "metre": "m", "meters": "m", "metres": "m", "kgs": "kg",
                "kilogram": "kg", "coils": "coil", "boxes": "box", "packs": "pack", "packet": "pack",
                "sets": "set", "pairs": "pair", "rolls": "roll"}
XLSX_NS = {"m": "http://schemas.openxmlformats.org/spreadsheetml/2006/main",
           "r": "http://schemas.openxmlformats.org/officeDocument/2006/relationships",
           "pr": "http://schemas.openxmlformats.org/package/2006/relationships"}


def _num_text(v) -> str:
    """Turn a spreadsheet number into text without a stray '.0'."""
    try:
        f = float(v)
    except (TypeError, ValueError):
        return str(v)
    return str(int(f)) if f.is_integer() and abs(f) < 1e15 else repr(f)


def _col_index(ref: str) -> int:
    n = 0
    for ch in re.match(r"[A-Z]+", ref).group(0):
        n = n * 26 + ord(ch) - 64
    return n - 1


def _read_xlsx(raw: bytes) -> list[tuple[int, list[str]]]:
    """Minimal .xlsx reader (first sheet) using only the standard library."""
    try:
        zf = zipfile.ZipFile(io.BytesIO(raw))
    except zipfile.BadZipFile:
        raise HTTPException(422, "This does not look like a valid Excel (.xlsx) file")
    if sum(i.file_size for i in zf.infolist()) > 40_000_000:
        raise HTTPException(422, "This Excel file is too large to read")

    def load(name: str):
        data = zf.read(name)
        if b"<!DOCTYPE" in data[:2000].upper() or b"<!ENTITY" in data.upper():
            raise HTTPException(422, "This Excel file has unexpected content")
        return ET.fromstring(data)

    try:
        sheet_path = "xl/worksheets/sheet1.xml"
        if "xl/workbook.xml" in zf.namelist() and "xl/_rels/workbook.xml.rels" in zf.namelist():
            wb = load("xl/workbook.xml")
            first = wb.find("m:sheets/m:sheet", XLSX_NS)
            rid = first.get("{%s}id" % XLSX_NS["r"]) if first is not None else None
            if rid:
                for rel in load("xl/_rels/workbook.xml.rels").findall("pr:Relationship", XLSX_NS):
                    if rel.get("Id") == rid:
                        t = rel.get("Target").lstrip("/")
                        sheet_path = t if t.startswith("xl/") else "xl/" + t
        strings: list[str] = []
        if "xl/sharedStrings.xml" in zf.namelist():
            for si in load("xl/sharedStrings.xml").findall("m:si", XLSX_NS):
                strings.append("".join(t.text or "" for t in si.iter("{%s}t" % XLSX_NS["m"])))
        sheet = load(sheet_path)
        out: list[tuple[int, list[str]]] = []
        for row in sheet.iter("{%s}row" % XLSX_NS["m"]):
            if len(out) > IMPORT_MAX_ROWS + 1:
                raise HTTPException(422, f"Too many rows - upload at most {IMPORT_MAX_ROWS} rows at a time")
            cells: dict[int, str] = {}
            for c in row.findall("m:c", XLSX_NS):
                ref, kind = c.get("r") or "", c.get("t")
                v = c.find("m:v", XLSX_NS)
                if kind == "inlineStr":
                    text = "".join(t.text or "" for t in c.iter("{%s}t" % XLSX_NS["m"]))
                elif v is None or v.text is None:
                    continue
                elif kind == "s":
                    text = strings[int(v.text)] if int(v.text) < len(strings) else ""
                elif kind in ("str", "e"):
                    text = v.text
                elif kind == "b":
                    text = "1" if v.text == "1" else "0"
                else:
                    text = _num_text(v.text)
                if ref and re.match(r"[A-Z]+\d+$", ref):
                    cells[_col_index(ref)] = text
                else:
                    cells[len(cells)] = text
            if cells:
                out.append((int(row.get("r") or len(out) + 1), [cells.get(i, "") for i in range(max(cells) + 1)]))
        return out
    except HTTPException:
        raise
    except (KeyError, ET.ParseError, ValueError, AttributeError, IndexError):
        raise HTTPException(422, "Could not read this Excel file. Try saving it again as .xlsx or as CSV.")


def _read_csv(raw: bytes) -> list[tuple[int, list[str]]]:
    try:
        text = raw.decode("utf-8-sig")
    except UnicodeDecodeError:
        text = raw.decode("cp1252", errors="replace")           # Excel's "CSV" on Windows
    first = text.split("\n", 1)[0]
    delim = max((",", ";", "\t"), key=first.count)
    out = []
    for n, cells in enumerate(csv.reader(io.StringIO(text), delimiter=delim), start=1):
        if any(c.strip() for c in cells):
            if len(out) > IMPORT_MAX_ROWS + 1:
                raise HTTPException(422, f"Too many rows - upload at most {IMPORT_MAX_ROWS} rows at a time")
            out.append((n, [c.strip() for c in cells]))
    return out


def read_records(kind: str, raw: bytes, filename: str) -> list[tuple[int, dict]]:
    low = filename.lower()
    if raw[:2] == b"PK" or low.endswith(".xlsx"):
        table = _read_xlsx(raw)
    elif low.endswith(".xls"):
        raise HTTPException(422, "Old .xls files are not supported. In Excel choose Save As and pick .xlsx or CSV.")
    else:
        table = _read_csv(raw)
    if not table:
        raise HTTPException(422, "The file is empty")
    cols = ITEM_COLS if kind == "items" else CUSTOMER_COLS
    header = [_key(h) for h in table[0][1]]
    where: dict[str, int] = {}
    for field, names in cols.items():
        for i, h in enumerate(header):
            if h in names:
                where[field] = i
                break
    need = ["name", "sell_price"] if kind == "items" else ["name", "phone"]
    missing = [n for n in need if n not in where]
    if missing:
        pretty = {"name": "Name", "sell_price": "Selling price", "phone": "Mobile"}
        raise HTTPException(422, "The first row must have these column headings: " + ", ".join(pretty[m] for m in missing)
                            + ". Download the sample file to see the layout.")
    recs = []
    for rownum, cells in table[1:]:
        rec = {f: cells[i].strip() for f, i in where.items() if i < len(cells) and cells[i].strip() != ""}
        if rec:
            recs.append((rownum, rec))
    if not recs:
        raise HTTPException(422, "The file has headings but no rows")
    return recs


def _parse_num(v: str, label: str) -> float:
    t = re.sub(r"rs\.?|inr|[\u20B9,%\s]", "", v, flags=re.I)
    try:
        return float(t)
    except ValueError:
        raise ValueError(f"{label} '{v}' is not a number")


def _problems(e: ValidationError) -> str:
    return "; ".join((str(x["loc"][0]) + ": " if x["loc"] else "") + x["msg"].replace("Value error, ", "") for x in e.errors())[:200]


def _item_from_rec(rec: dict) -> ItemIn:
    if "name" not in rec:
        raise ValueError("Name is missing")
    if "sell_price" not in rec:
        raise ValueError("Selling price is missing")
    unit = rec.get("unit", "pcs").lower().strip().rstrip(".")
    unit = UNIT_ALIASES.get(unit, unit) or "pcs"
    if unit not in UNITS:
        raise ValueError(f"Unit '{rec['unit']}' is not one of: " + ", ".join(UNITS))
    stock = _parse_num(rec["stock"], "Stock") if "stock" in rec else 0
    if unit in WHOLE_UNITS and stock != int(stock):
        raise ValueError(f"Stock of an item sold in '{unit}' must be a whole number")
    hsn = re.sub(r"\D", "", rec.get("hsn", ""))
    return ItemIn(
        name=rec.get("name", ""), spec=rec.get("spec", ""), brand=rec.get("brand", ""), category=rec.get("category", ""),
        unit=unit, sell_price=_parse_num(rec["sell_price"], "Selling price"),
        cost_price=_parse_num(rec["cost_price"], "Buying price") if "cost_price" in rec else 0,
        gst_rate=_parse_num(rec["gst_rate"], "GST") if "gst_rate" in rec else 18, hsn=hsn,
        warranty_months=int(_parse_num(rec["warranty_months"], "Warranty")) if "warranty_months" in rec else 0,
        low_stock=_parse_num(rec["low_stock"], "Low stock") if "low_stock" in rec else 0, opening_stock=stock,
        barcode=rec.get("barcode", "").strip())


def _kind_from_text(t: str) -> str:
    t = t.lower()
    for word, k in (("elec", "electrician"), ("contr", "contractor"), ("bus", "business"), ("shop", "business"),
                    ("dealer", "business"), ("whole", "business")):
        if word in t:
            return k
    return "retail"


def _customer_from_rec(rec: dict) -> CustomerIn:
    if "name" not in rec:
        raise ValueError("Name is missing")
    if "phone" not in rec:
        raise ValueError("Mobile number is missing")
    return CustomerIn(name=rec.get("name", ""), phone=rec.get("phone", ""), kind=_kind_from_text(rec.get("kind", "")),
                      address=rec.get("address", ""), gstin=rec.get("gstin", "").upper().replace(" ", ""),
                      notes=rec.get("notes", ""),
                      opening_balance=_parse_num(rec["opening_balance"], "Old balance") if "opening_balance" in rec else 0)



def seed_demo_data() -> None:
    """Load bundled demo CSVs once, and only into a completely empty shop database.

    Set ELEC_DEMO_DATA=0 to disable first-run demo data.
    """
    if os.environ.get("ELEC_DEMO_DATA", "1").strip().lower() in ("0", "false", "no", "off"):
        return
    items_file = BASE / "sample-data" / "sample-items.csv"
    customers_file = BASE / "sample-data" / "sample-customers.csv"
    if not items_file.is_file() or not customers_file.is_file():
        return

    with db() as con:
        con.execute("BEGIN IMMEDIATE")
        already_seeded = meta_get(con, "demo_data_loaded") == "1"
        if already_seeded:
            if meta_get(con, "demo_activity_loaded") == "1":
                return
            # Upgrade only the app's own earlier first-run demo database. Never add
            # transactions to a shop that has started recording real activity.
            activity_tables = ("bills", "payments", "suppliers", "purchases", "supplier_payments", "credit_notes", "quotes")
            if any(con.execute(f"SELECT 1 FROM {table} LIMIT 1").fetchone() for table in activity_tables):
                return
            if con.execute("SELECT COUNT(*) FROM items").fetchone()[0] != 15:
                return
            if con.execute("SELECT COUNT(*) FROM customers").fetchone()[0] != 15:
                return
        else:
            # A brand-new database must be completely empty before the initial demo load.
            protected_tables = (
                "items", "customers", "bills", "payments", "stock_moves",
                "suppliers", "purchases", "supplier_payments", "credit_notes",
                "quotes",
            )
            if any(con.execute(f"SELECT 1 FROM {table} LIMIT 1").fetchone() for table in protected_tables):
                return
            item_rows = read_records("items", items_file.read_bytes(), items_file.name)
            customer_rows = read_records("customers", customers_file.read_bytes(), customers_file.name)
            if not item_rows or not customer_rows:
                raise RuntimeError("Demo CSV files must both contain at least one data row")

            for _, rec in item_rows:
                item = _item_from_rec(rec)
                if item.unit in WHOLE_UNITS and item.opening_stock != int(item.opening_stock):
                    raise RuntimeError(f"Demo stock for {item.name} must be a whole number")
                _insert_item(con, item)

            for _, rec in customer_rows:
                customer = _customer_from_rec(rec)
                con.execute(
                    """INSERT INTO customers(name,phone,kind,address,gstin,notes,created_at,opening_balance)
                       VALUES (?,?,?,?,?,?,?,?)""",
                    (customer.name, customer.phone, customer.kind, customer.address, customer.gstin,
                     customer.notes, now_iso(), r2(customer.opening_balance)),
                )

        # Populate the remaining modules with linked, fictional demo activity.
        # IDs are resolved by natural keys so this remains safe if CSV row order changes.
        items = {}
        for r in con.execute("SELECT id,name FROM items"):
            items[r["name"]] = r["id"]
        customers = {}
        for r in con.execute("SELECT id,name FROM customers"):
            customers[r["name"]] = r["id"]
        stamp = now_iso()
        day = today()

        supplier_rows = [
            ("Shree Electrical Distributors", "9123456701", "Fazalganj, Kanpur", 3500),
            ("BrightLite India Supply", "9123456702", "Panki Industrial Area, Kanpur", 0),
            ("PowerTech Wholesale", "9123456703", "Dada Nagar, Kanpur", 12500),
        ]
        suppliers = {}
        for name, phone, address, opening in supplier_rows:
            cur = con.execute(
                "INSERT INTO suppliers(name,phone,address,notes,opening_balance,created_at) VALUES (?,?,?,?,?,?)",
                (name, phone, address, "Fictional demo supplier", opening, stamp))
            suppliers[name] = cur.lastrowid

        def demo_amount(rate, qty, gst_rate):
            total = r2(rate * qty)
            taxable = r2(total / (1 + gst_rate / 100))
            return total, taxable, r2(total - taxable)

        # Purchases increase inventory and create supplier balances/payments.
        purchase_specs = [
            ("Shree Electrical Distributors", "SD- DEMO-101", 0, [("FR PVC House Wire", 3, 1850), ("MCB Single Pole", 12, 132)]),
            ("BrightLite India Supply", "BL-DEMO-204", 2, [("LED Bulb", 30, 64), ("LED Tube Light", 12, 205)]),
            ("PowerTech Wholesale", "PT-DEMO-087", 1, [("Ceiling Fan", 3, 2050), ("Exhaust Fan", 4, 590)]),
            ("Shree Electrical Distributors", "SD-DEMO-119", 0, [("Modular Switch", 40, 31), ("Modular Socket", 20, 96)]),
        ]
        for supplier_name, invoice, age, lines in purchase_specs:
            purchase_date = (day - timedelta(days=age + 2)).isoformat()
            total = taxable = gst = subtotal = 0.0
            prepared = []
            for item_name, qty, rate in lines:
                it = con.execute("SELECT * FROM items WHERE id=?", (items[item_name],)).fetchone()
                amount, tx, tax = demo_amount(rate, qty, it["gst_rate"])
                subtotal = r2(subtotal + amount)
                taxable = r2(taxable + tx)
                gst = r2(gst + tax)
                prepared.append((it, qty, rate, amount, tx, tax))
            total = r2(subtotal)
            paid = r2(total * (0.65 if age == 0 else 1.0))
            cur = con.execute(
                """INSERT INTO purchases(supplier_id,invoice_no,purchase_date,subtotal,discount,total,taxable,gst,paid,mode,note,created_at)
                   VALUES (?,?,?,?,?,?,?,?,?,?,?,?)""",
                (suppliers[supplier_name], invoice, purchase_date, subtotal, 0, total, taxable, gst, paid,
                 "BANK", "Fictional demo purchase", stamp))
            pid = cur.lastrowid
            for it, qty, rate, amount, tx, tax in prepared:
                con.execute(
                    """INSERT INTO purchase_lines(purchase_id,item_id,name,spec,brand,unit,qty,rate,gst_rate,hsn,line_total,taxable,gst)
                       VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                    (pid, it["id"], it["name"], it["spec"], it["brand"], it["unit"], qty, rate, it["gst_rate"],
                     it["hsn"], amount, tx, tax))
                old = con.execute("SELECT stock,cost_price FROM items WHERE id=?", (it["id"],)).fetchone()
                cost = r2((old["stock"] * old["cost_price"] + qty * r2(amount / qty)) / (old["stock"] + qty))
                con.execute("UPDATE items SET stock=round(stock+?,3),cost_price=? WHERE id=?", (qty, cost, it["id"]))
                con.execute("INSERT INTO stock_moves(item_id,qty,reason,ref,note,created_at) VALUES (?,?,?,?,?,?)",
                            (it["id"], qty, "PURCHASE", f"PUR-DEMO-{pid:04d}", supplier_name, stamp))
            if paid:
                con.execute(
                    "INSERT INTO supplier_payments(supplier_id,purchase_id,amount,mode,note,paid_on,created_at) VALUES (?,?,?,?,?,?,?)",
                    (suppliers[supplier_name], pid, paid, "BANK", "Demo payment with purchase", purchase_date, stamp))

        # Customer-specific pricing demonstrates negotiated contractor rates.
        con.execute("INSERT OR REPLACE INTO customer_prices(customer_id,item_id,price) VALUES (?,?,?)",
                    (customers["Sharma Builders"], items["Modular Switch"], 42))
        con.execute("INSERT OR REPLACE INTO customer_prices(customer_id,item_id,price) VALUES (?,?,?)",
                    (customers["Kumar Electricals"], items["LED Bulb"], 82))

        def add_demo_bill(customer_name, age, line_specs, paid_ratio, mode, note):
            cust_id = customers[customer_name]
            bill_date = (day - timedelta(days=age)).isoformat()
            prepared = []
            subtotal = taxable = gst = 0.0
            for item_name, qty in line_specs:
                it = con.execute("SELECT * FROM items WHERE id=?", (items[item_name],)).fetchone()
                rate = it["sell_price"]
                amount, tx, tax = demo_amount(rate, qty, it["gst_rate"])
                prepared.append((it, qty, rate, amount, tx, tax))
                subtotal = r2(subtotal + amount)
                taxable = r2(taxable + tx)
                gst = r2(gst + tax)
            paid = r2(subtotal * paid_ratio)
            cur = con.execute(
                """INSERT INTO bills(customer_id,customer_name,customer_phone,customer_gstin,customer_address,bill_date,
                   subtotal,discount,total,taxable,gst,paid,mode,note,created_at)
                   SELECT id,name,phone,gstin,address,?,?,?,?,?,?,?,?,?,? FROM customers WHERE id=?""",
                (bill_date, subtotal, 0, subtotal, taxable, gst, paid, mode, note, stamp, cust_id))
            bid = cur.lastrowid
            for it, qty, rate, amount, tx, tax in prepared:
                warranty = add_months(day - timedelta(days=age), it["warranty_months"]).isoformat() if it["warranty_months"] else None
                serial = f"DEMO-{bid:04d}-{it['id']:03d}" if it["warranty_months"] else ""
                con.execute(
                    """INSERT INTO bill_lines(bill_id,item_id,name,spec,brand,unit,qty,rate,gst_rate,hsn,line_total,taxable,gst,
                       serial,warranty_until,cost) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                    (bid, it["id"], it["name"], it["spec"], it["brand"], it["unit"], qty, rate, it["gst_rate"],
                     it["hsn"], amount, tx, tax, serial, warranty, it["cost_price"]))
                con.execute("UPDATE items SET stock=round(stock-?,3) WHERE id=?", (qty, it["id"]))
                con.execute("INSERT INTO stock_moves(item_id,qty,reason,ref,note,created_at) VALUES (?,?,?,?,?,?)",
                            (it["id"], -qty, "SALE", f"INV-{bid:05d}", customer_name, stamp))
            if paid:
                con.execute(
                    "INSERT INTO payments(customer_id,bill_id,amount,mode,note,paid_on,created_at) VALUES (?,?,?,?,?,?,?)",
                    (cust_id, bid, paid, mode, "Demo collection at billing", bill_date, stamp))
            return bid

        bill_ids = []
        bill_ids.append(add_demo_bill("Amit Verma", 1, [("FR PVC House Wire", 1), ("MCB Single Pole", 2), ("Modular Switch", 6)], 1.0, "UPI", "Home wiring materials"))
        bill_ids.append(add_demo_bill("Sanjay Gupta", 3, [("FR PVC House Wire", 2), ("MCB Double Pole", 2), ("RCCB", 1)], 0.45, "BANK", "Apartment electrical work"))
        bill_ids.append(add_demo_bill("Neha Electrical Works", 5, [("LED Bulb", 10), ("LED Tube Light", 4), ("Modular Socket", 8)], 1.0, "UPI", "Shop replenishment"))
        bill_ids.append(add_demo_bill("Sharma Builders", 7, [("Flexible Cable 3 Core", 45), ("MCB Single Pole", 8), ("Contactor", 2)], 0.30, "BANK", "Commercial project supply"))
        bill_ids.append(add_demo_bill("Mohit Yadav", 9, [("Ceiling Fan", 1), ("LED Bulb", 4)], 1.0, "CASH", "Residential purchase"))
        bill_ids.append(add_demo_bill("Arun Singh", 11, [("Modular Switch", 12), ("Insulation Tape", 5)], 1.0, "UPI", "Electrician counter sale"))
        bill_ids.append(add_demo_bill("Kumar Electricals", 14, [("MCB Double Pole", 4), ("LED Bulb", 12)], 0.60, "BANK", "Wholesale order"))
        bill_ids.append(add_demo_bill("Deepak Mishra", 18, [("Ceiling Fan", 1), ("Exhaust Fan", 1)], 1.0, "CARD", "Fan purchase"))
        bill_ids.append(add_demo_bill("Vikas Pal", 22, [("FR PVC House Wire", 1), ("Modular Socket", 4)], 0.50, "UPI", "Site material"))
        bill_ids.append(add_demo_bill("R K Construction", 26, [("Flexible Cable 3 Core", 60), ("MCB Single Pole", 10), ("RCCB", 1)], 0.25, "BANK", "Building wiring phase 1"))
        # A separate collection against older/opening customer dues.
        for cname, amount, mode in (("Amit Verma", 1200, "UPI"), ("Sanjay Gupta", 2500, "BANK"),
                                    ("Sharma Builders", 5000, "BANK"), ("Vikas Pal", 900, "CASH")):
            con.execute("INSERT INTO payments(customer_id,bill_id,amount,mode,note,paid_on,created_at) VALUES (?,?,?, ?,?,?,?)",
                        (customers[cname], None, amount, mode, "Demo khata collection", (day - timedelta(days=1)).isoformat(), stamp))

        # One partial return creates a visible credit note and puts stock back.
        return_bill = bill_ids[4]
        sold = con.execute("SELECT * FROM bill_lines WHERE bill_id=? AND item_id=? ORDER BY id LIMIT 1",
                           (return_bill, items["LED Bulb"])).fetchone()
        if sold:
            amount, tx, tax = demo_amount(sold["rate"], 1, sold["gst_rate"])
            cur = con.execute(
                """INSERT INTO credit_notes(bill_id,customer_id,customer_name,customer_phone,customer_gstin,note_date,
                   total,taxable,gst,refund,mode,reason,created_at)
                   SELECT b.id,b.customer_id,b.customer_name,b.customer_phone,b.customer_gstin,?,?,?,?,?,?,?,?
                   FROM bills b WHERE b.id=?""",
                ((day - timedelta(days=2)).isoformat(), amount, tx, tax, amount, "UPI", "One LED bulb returned - demo", stamp, return_bill))
            nid = cur.lastrowid
            con.execute(
                """INSERT INTO credit_note_lines(note_id,bill_line_id,item_id,name,spec,brand,unit,qty,gst_rate,hsn,
                   line_total,taxable,gst,cost,restock) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (nid, sold["id"], sold["item_id"], sold["name"], sold["spec"], sold["brand"], sold["unit"], 1,
                 sold["gst_rate"], sold["hsn"], amount, tx, tax, sold["cost"], 1))
            con.execute("UPDATE items SET stock=round(stock+1,3) WHERE id=?", (sold["item_id"],))
            con.execute("INSERT INTO stock_moves(item_id,qty,reason,ref,note,created_at) VALUES (?,?,?,?,?,?)",
                        (sold["item_id"], 1, "RETURN", f"CN-{nid:05d}", "Demo customer return", stamp))

        # Open, converted and cancelled quotations make the quotations screen useful.
        quote_specs = [
            ("Pooja Enterprises", 0, [("Contactor", 4), ("Control Relay", 6)], "Office panel maintenance"),
            ("Sunrise Facility Services", 1, [("LED Tube Light", 24), ("LED Bulb", 40)], "Annual lighting replacement"),
            ("R K Construction", 2, [("FR PVC House Wire", 5), ("RCCB", 3)], "Apartment project estimate"),
            ("Imran Khan", 3, [("Ceiling Fan", 2), ("Modular Switch", 10)], "Home renovation estimate"),
        ]
        for cname, age, lines, note in quote_specs:
            prepared = []
            subtotal = taxable = gst = 0.0
            for item_name, qty in lines:
                it = con.execute("SELECT * FROM items WHERE id=?", (items[item_name],)).fetchone()
                amount, tx, tax = demo_amount(it["sell_price"], qty, it["gst_rate"])
                prepared.append((it, qty, it["sell_price"], amount, tx, tax))
                subtotal = r2(subtotal + amount)
                taxable = r2(taxable + tx)
                gst = r2(gst + tax)
            qdate = day - timedelta(days=age)
            cur = con.execute(
                """INSERT INTO quotes(customer_id,customer_name,customer_phone,quote_date,valid_until,subtotal,discount,total,
                   taxable,gst,note,status,created_at) SELECT id,name,phone,?,?,?,?,?,?,?,?,?,? FROM customers WHERE id=?""",
                (qdate.isoformat(), (qdate + timedelta(days=15)).isoformat(), subtotal, 0, subtotal, taxable, gst,
                 note, "OPEN", stamp, customers[cname]))
            qid = cur.lastrowid
            for it, qty, rate, amount, tx, tax in prepared:
                con.execute(
                    """INSERT INTO quote_lines(quote_id,item_id,name,spec,brand,unit,qty,rate,gst_rate,hsn,line_total,taxable,gst)
                       VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                    (qid, it["id"], it["name"], it["spec"], it["brand"], it["unit"], qty, rate, it["gst_rate"],
                     it["hsn"], amount, tx, tax))
        # One supplier payment against the old opening balance.
        con.execute("INSERT INTO supplier_payments(supplier_id,purchase_id,amount,mode,note,paid_on,created_at) VALUES (?,?,?,?,?,?,?)",
                    (suppliers["PowerTech Wholesale"], None, 2500, "BANK", "Demo payment against old balance",
                     (day - timedelta(days=1)).isoformat(), stamp))
        meta_set(con, "demo_data_loaded", "1")
        meta_set(con, "demo_data_loaded_at", meta_get(con, "demo_data_loaded_at") or now_iso())
        meta_set(con, "demo_activity_loaded", "1")
        meta_set(con, "demo_activity_loaded_at", now_iso())


# Run after the CSV import parsers and model validators have been defined.
seed_demo_data()

def plan_import(con, kind: str, recs: list[tuple[int, dict]], update: bool) -> list[dict]:
    plan, seen = [], set()
    for rownum, rec in recs:
        e = {"row": rownum, "action": "error", "label": rec.get("name", ""), "message": "", "rec": rec, "data": None, "id": None}
        plan.append(e)
        try:
            data = _item_from_rec(rec) if kind == "items" else _customer_from_rec(rec)
            if kind == "items":
                k = (data.name.lower(), data.spec.lower(), data.brand.lower())
                ex = con.execute("SELECT id FROM items WHERE lower(name)=? AND lower(spec)=? AND lower(brand)=?", k).fetchone()
                e["label"] = " ".join(x for x in (data.name, data.spec, data.brand) if x)
            else:
                k = data.phone
                ex = con.execute("SELECT id FROM customers WHERE phone=?", (k,)).fetchone()
                e["label"] = f"{data.name} ({data.phone})"
        except ValidationError as ve:
            e["message"] = _problems(ve)
            continue
        except ValueError as ve:
            e["message"] = str(ve)
            continue
        if k in seen:
            e["message"] = "Repeated in this file"
            continue
        seen.add(k)
        e["data"] = data
        if ex:
            e["id"] = ex["id"]
            e["action"] = "update" if update else "skip"
            e["message"] = "" if update else "Already exists"
        else:
            e["action"] = "new"
    return plan


def apply_import(con, kind: str, plan: list[dict]) -> None:
    for e in plan:
        if e["action"] == "new":
            try:
                if kind == "items":
                    _insert_item(con, e["data"])
                else:
                    d = e["data"]
                    con.execute("INSERT INTO customers(name,phone,kind,address,gstin,notes,created_at,opening_balance) VALUES (?,?,?,?,?,?,?,?)",
                                (d.name, d.phone, d.kind, d.address, d.gstin, d.notes, now_iso(), r2(d.opening_balance)))
            except HTTPException as he:
                e["action"], e["message"] = "error", str(he.detail)
            except sqlite3.IntegrityError:
                e["action"], e["message"] = "error", "Already exists"
        elif e["action"] == "update":
            d, rec = e["data"], e["rec"]
            if kind == "items":      # only the columns present in the file; stock is never changed here
                cols = {"category": d.category, "unit": d.unit, "sell_price": r2(d.sell_price), "cost_price": r2(d.cost_price),
                        "gst_rate": d.gst_rate, "hsn": d.hsn, "warranty_months": d.warranty_months, "low_stock": r3(d.low_stock),
                        "barcode": d.barcode}
                table = "items"
            else:                    # the old balance is never overwritten by an upload
                cols = {"name": d.name, "kind": d.kind, "address": d.address, "gstin": d.gstin, "notes": d.notes}
                table = "customers"
            cols = {k: v for k, v in cols.items() if k in rec or (k == "kind" and "kind" in rec)}
            if cols:
                try:
                    con.execute(f"UPDATE {table} SET " + ",".join(f"{k}=?" for k in cols) + " WHERE id=?", (*cols.values(), e["id"]))
                except sqlite3.IntegrityError:
                    e["action"], e["message"] = "error", "This barcode is already used by another item"


@app.post("/api/import/{kind}", dependencies=OWN)
async def import_upload(kind: str, request: Request, filename: str = "", commit: bool = False, update: bool = False):
    if kind not in ("items", "customers"):
        raise HTTPException(404, "Unknown upload type")
    cl = request.headers.get("content-length")
    if cl and cl.isdigit() and int(cl) > IMPORT_MAX_BYTES:
        raise HTTPException(413, "File is too large (limit 3 MB)")
    raw = await request.body()
    if len(raw) > IMPORT_MAX_BYTES:
        raise HTTPException(413, "File is too large (limit 3 MB)")
    if not raw:
        raise HTTPException(422, "No file received")
    recs = read_records(kind, raw, filename)
    with db() as con:
        if commit:
            con.execute("BEGIN IMMEDIATE")
        plan = plan_import(con, kind, recs, update)
        if commit:
            apply_import(con, kind, plan)
    count = lambda a: sum(1 for e in plan if e["action"] == a)      # noqa: E731  (after apply, so late errors are counted)
    return {
        "committed": commit, "total": len(plan), "new": count("new"), "update": count("update"), "skipped": count("skip"),
        "error_count": count("error"),
        "errors": [{"row": e["row"], "label": e["label"], "message": e["message"]} for e in plan if e["action"] == "error"][:100],
        "preview": [{"row": e["row"], "action": e["action"], "label": e["label"]} for e in plan if e["action"] in ("new", "update")][:8],
    }


@app.get("/api/import/template/{kind}", dependencies=OWN)
def import_template(kind: str):
    if kind == "items":
        rows = [["Name", "Spec", "Brand", "Category", "Unit", "Selling price (with GST)", "Buying price", "GST %", "HSN",
                 "Warranty (months)", "Low stock alert", "Stock now", "Barcode"],
                ["FR PVC House Wire", "1.5 sq mm", "Polycab", "Wires & Cables", "m", 26, 22, 18, 8544, 0, 200, 1500, ""],
                ["MCB Single Pole", "16A C-curve", "Legrand", "Switchgear", "pcs", 175, 140, 18, 8536, 12, 10, 40, "8901234567890"]]
    elif kind == "customers":
        rows = [["Name", "Mobile", "Type", "Address", "GSTIN", "Notes", "Old balance"],
                ["Ravi Kumar", "9876543210", "Electrician", "Main Road", "", "Pays on the 1st", 12500],
                ["Sharma Constructions", "9123456780", "Contractor", "Sector 5", "", "", 0]]
    else:
        raise HTTPException(404, "Unknown upload type")
    buf = io.StringIO()
    csv.writer(buf).writerows(rows)
    return Response("\ufeff" + buf.getvalue(), media_type="text/csv; charset=utf-8",
                    headers={"Content-Disposition": f'attachment; filename="sample-{kind}.csv"'})


# ------------------------------------------------------ suppliers and purchases
def purchase_number(pid: int) -> str:
    return f"PUR-{pid:05d}"


def quote_number(qid: int) -> str:
    return f"QT-{qid:05d}"


class SupplierIn(BaseModel):
    name: str = Field(min_length=2, max_length=80)
    phone: str = Field(default="", max_length=20)
    gstin: str = Field(default="", max_length=15)
    address: str = Field(default="", max_length=200)
    notes: str = Field(default="", max_length=200)
    opening_balance: float = Field(default=0, ge=0, le=MAX_MONEY)       # what you already owed them before this app

    @field_validator("name", "address", "notes")
    @classmethod
    def _clean(cls, v):
        return clean_text(v)

    @field_validator("phone")
    @classmethod
    def _phone(cls, v):
        v = clean_text(v)
        return normalize_phone(v) if v else ""

    @field_validator("gstin")
    @classmethod
    def _gstin(cls, v):
        return clean_gstin(v)


class PurchaseLineIn(BaseModel):
    item_id: int
    qty: float = Field(gt=0, le=1_000_000)
    rate: float = Field(ge=0, le=MAX_MONEY)             # what you pay per unit, GST included


class PurchaseIn(BaseModel):
    supplier_id: int
    invoice_no: str = Field(default="", max_length=40)
    purchase_date: str = ""
    lines: list[PurchaseLineIn] = Field(min_length=1, max_length=80)
    discount: float = Field(default=0, ge=0, le=MAX_MONEY)
    paid: float = Field(default=0, ge=0, le=MAX_MONEY)
    mode: Literal["CASH", "UPI", "CARD", "BANK", "CHEQUE"] = "CASH"
    note: str = Field(default="", max_length=200)

    @field_validator("invoice_no", "note")
    @classmethod
    def _clean(cls, v):
        return clean_text(v)


class SupplierPayIn(BaseModel):
    amount: float = Field(gt=0, le=MAX_MONEY)
    mode: Literal["CASH", "UPI", "CARD", "BANK", "CHEQUE"] = "CASH"
    note: str = Field(default="", max_length=120)


def supplier_row(con, sid: int):
    r = con.execute(f"SELECT s.*, {supplier_balance_sql()} AS balance FROM suppliers s WHERE id=?", (sid,)).fetchone()
    if not r:
        raise HTTPException(404, "Supplier not found")
    d = dict(r)
    d["balance"] = r2(d["balance"])
    return d


@app.get("/api/suppliers", dependencies=OWN)
def suppliers_list(q: str = "", owing: bool = False):
    sql = f"SELECT s.*, {supplier_balance_sql()} AS balance FROM suppliers s WHERE 1=1"
    args: list = []
    for word in clean_text(q).lower().split()[:4]:
        sql += " AND lower(s.name||' '||s.phone) LIKE ?"
        args.append(f"%{word}%")
    sql += " ORDER BY s.name LIMIT 1000"
    with db() as con:
        rows = [dict(r, balance=r2(r["balance"])) for r in con.execute(sql, args)]
    if owing:
        rows = sorted((r for r in rows if r["balance"] > 0.004), key=lambda r: -r["balance"])
    return rows


@app.post("/api/suppliers", status_code=201, dependencies=OWN)
def supplier_create(body: SupplierIn):
    with db() as con:
        cur = con.execute("INSERT INTO suppliers(name,phone,gstin,address,notes,opening_balance,created_at) VALUES (?,?,?,?,?,?,?)",
                          (body.name, body.phone, body.gstin, body.address, body.notes, r2(body.opening_balance), now_iso()))
        return supplier_row(con, cur.lastrowid)


@app.get("/api/suppliers/{sid}", dependencies=OWN)
def supplier_get(sid: int):
    with db() as con:
        sup = supplier_row(con, sid)
        entries = []
        for p in con.execute("SELECT * FROM purchases WHERE supplier_id=?", (sid,)):
            cancelled = p["status"] != "ACTIVE"
            entries.append({"type": "PURCHASE", "id": p["id"], "date": p["purchase_date"], "at": p["created_at"],
                            "label": purchase_number(p["id"]) + (f" ({p['invoice_no']})" if p["invoice_no"] else "") + (" (cancelled)" if cancelled else ""),
                            "amount": 0 if cancelled else p["total"], "cancelled": cancelled})
        for p in con.execute("SELECT * FROM supplier_payments WHERE supplier_id=?", (sid,)):
            entries.append({"type": "PAYMENT", "id": p["id"], "date": p["paid_on"], "at": p["created_at"],
                            "label": f"Paid ({p['mode'].title()})" + (f" - {p['note']}" if p["note"] else ""),
                            "amount": -p["amount"], "cancelled": False})
        if sup["opening_balance"]:
            entries.append({"type": "OPENING", "id": 0, "date": sup["created_at"][:10], "at": sup["created_at"],
                            "label": "Old balance (before this app)", "amount": sup["opening_balance"], "cancelled": False})
        entries.sort(key=lambda e: (e["at"], e["id"]), reverse=True)
        return {"supplier": sup, "ledger": entries[:200]}


@app.patch("/api/suppliers/{sid}", dependencies=OWN)
def supplier_update(sid: int, body: SupplierIn):
    with db() as con:
        supplier_row(con, sid)
        con.execute("UPDATE suppliers SET name=?,phone=?,gstin=?,address=?,notes=?,opening_balance=? WHERE id=?",
                    (body.name, body.phone, body.gstin, body.address, body.notes, r2(body.opening_balance), sid))
        return supplier_row(con, sid)


@app.delete("/api/suppliers/{sid}", dependencies=OWN)
def supplier_delete(sid: int):
    with db() as con:
        sup = supplier_row(con, sid)
        if sup["opening_balance"] or any(con.execute(f"SELECT 1 FROM {t} WHERE supplier_id=? LIMIT 1", (sid,)).fetchone()
                                         for t in ("purchases", "supplier_payments")):
            raise HTTPException(409, "This supplier has purchases, payments or an old balance, so the record must be kept")
        con.execute("DELETE FROM suppliers WHERE id=?", (sid,))
        return {"ok": True}


@app.post("/api/suppliers/{sid}/payments", status_code=201, dependencies=OWN)
def supplier_payment(sid: int, body: SupplierPayIn):
    with db() as con:
        con.execute("BEGIN IMMEDIATE")
        sup = supplier_row(con, sid)
        owed = sup["balance"]
        if owed <= 0:
            raise HTTPException(409, "You do not owe this supplier anything")
        if r2(body.amount) > owed:
            raise HTTPException(409, f"You only owe this supplier {owed:g}. Check the amount.")
        con.execute("INSERT INTO supplier_payments(supplier_id,purchase_id,amount,mode,note,paid_on,created_at) VALUES (?,?,?,?,?,?,?)",
                    (sid, None, r2(body.amount), body.mode, clean_text(body.note), today().isoformat(), now_iso()))
        return {"ok": True, "balance": r2(owed - body.amount)}


def get_purchase(con, pid: int) -> dict:
    p = con.execute("SELECT p.*, s.name AS supplier_name, s.phone AS supplier_phone, s.gstin AS supplier_gstin "
                    "FROM purchases p JOIN suppliers s ON s.id=p.supplier_id WHERE p.id=?", (pid,)).fetchone()
    if not p:
        raise HTTPException(404, "Purchase not found")
    d = dict(p)
    d["number"] = purchase_number(d["id"])
    d["balance"] = r2(d["total"] - d["paid"]) if d["status"] == "ACTIVE" else 0
    d["lines"] = [dict(x) for x in con.execute("SELECT * FROM purchase_lines WHERE purchase_id=? ORDER BY id", (pid,))]
    return d


@app.post("/api/purchases", status_code=201, dependencies=OWN)
def purchase_create(body: PurchaseIn):
    """Goods bought from a supplier: stock goes up, the buying price is averaged, and what is unpaid is owed to them."""
    d = today()
    if body.purchase_date:
        try:
            d = date.fromisoformat(body.purchase_date)
        except ValueError:
            raise HTTPException(422, "Date must look like 2026-12-31")
        if d > today():
            raise HTTPException(422, "The purchase date cannot be in the future")
    with db() as con:
        con.execute("BEGIN IMMEDIATE")
        sup = supplier_row(con, body.supplier_id)
        items, need = load_items(con, body.lines)
        lines, t = price_lines(items, body.lines, body.discount)
        total, paid = t["total"], r2(body.paid)
        if paid > total:
            raise HTTPException(422, "Paid amount is more than the purchase total")
        cur = con.execute(
            """INSERT INTO purchases(supplier_id,invoice_no,purchase_date,subtotal,discount,total,taxable,gst,paid,mode,note,created_at)
               VALUES (?,?,?,?,?,?,?,?,?,?,?,?)""",
            (sup["id"], body.invoice_no, d.isoformat(), t["subtotal"], t["discount"], total, t["taxable"], t["gst"], paid,
             body.mode, body.note, now_iso()))
        pid = cur.lastrowid
        for x in lines:
            it = x["it"]
            con.execute(
                """INSERT INTO purchase_lines(purchase_id,item_id,name,spec,brand,unit,qty,rate,gst_rate,hsn,line_total,taxable,gst)
                   VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (pid, it["id"], it["name"], it["spec"], it["brand"], it["unit"], x["qty"], x["rate"], it["gst_rate"], it["hsn"],
                 x["total"], x["taxable"], x["gst"]))
            cur_it = con.execute("SELECT stock, cost_price FROM items WHERE id=?", (it["id"],)).fetchone()
            unit_cost = r2((x["taxable"] + x["gst"]) / x["qty"])            # what one unit really cost after the discount
            old = max(cur_it["stock"], 0)
            new_cost = r2((old * cur_it["cost_price"] + x["qty"] * unit_cost) / (old + x["qty"])) if old + x["qty"] else unit_cost
            con.execute("UPDATE items SET stock=round(stock+?,3), cost_price=? WHERE id=?", (x["qty"], new_cost, it["id"]))
            con.execute("INSERT INTO stock_moves(item_id,qty,reason,ref,note,created_at) VALUES (?,?,?,?,?,?)",
                        (it["id"], x["qty"], "PURCHASE", purchase_number(pid), sup["name"], now_iso()))
        if paid > 0:
            con.execute("INSERT INTO supplier_payments(supplier_id,purchase_id,amount,mode,note,paid_on,created_at) VALUES (?,?,?,?,?,?,?)",
                        (sup["id"], pid, paid, body.mode, "With the purchase", d.isoformat(), now_iso()))
        return get_purchase(con, pid)


@app.get("/api/purchases", dependencies=OWN)
def purchases_list(date_from: str = "", date_to: str = "", q: str = "", supplier_id: int | None = None, limit: int = 200):
    sql = "SELECT p.*, s.name AS supplier_name FROM purchases p JOIN suppliers s ON s.id=p.supplier_id WHERE 1=1"
    args: list = []
    for val, op in ((date_from, ">="), (date_to, "<=")):
        if val:
            try:
                date.fromisoformat(val)
            except ValueError:
                raise HTTPException(422, "Dates must look like 2026-12-31")
            sql += f" AND p.purchase_date {op} ?"
            args.append(val)
    if supplier_id is not None:
        sql += " AND p.supplier_id=?"
        args.append(supplier_id)
    for word in clean_text(q).lower().split()[:4]:
        sql += " AND lower(s.name||' '||p.invoice_no||' pur-'||substr('00000'||p.id,-5)) LIKE ?"
        args.append(f"%{word}%")
    sql += " ORDER BY p.id DESC LIMIT ?"
    args.append(max(1, min(limit, 500)))
    with db() as con:
        out = []
        for r in con.execute(sql, args):
            d = dict(r)
            d["number"] = purchase_number(d["id"])
            d["balance"] = r2(d["total"] - d["paid"]) if d["status"] == "ACTIVE" else 0
            out.append(d)
        return out


@app.get("/api/purchases/{pid}", dependencies=OWN)
def purchase_get(pid: int):
    with db() as con:
        return get_purchase(con, pid)


@app.post("/api/purchases/{pid}/cancel", dependencies=OWN)
def purchase_cancel(pid: int, body: CancelIn):
    """Entered by mistake: take the stock back out. Money already paid stays with the supplier as an advance."""
    with db() as con:
        con.execute("BEGIN IMMEDIATE")
        p = get_purchase(con, pid)
        if p["status"] != "ACTIVE":
            raise HTTPException(409, "This purchase is already cancelled")
        need: dict[int, float] = defaultdict(float)
        for ln in p["lines"]:
            need[ln["item_id"]] += ln["qty"]
        for iid, q in need.items():
            it = con.execute("SELECT name, spec, unit, stock FROM items WHERE id=?", (iid,)).fetchone()
            if r3(q) > r3(it["stock"]):
                label = " ".join(x for x in (it["name"], it["spec"]) if x)
                raise HTTPException(409, f"Only {it['stock']:g} {it['unit']} of {label} is left, so this purchase cannot be cancelled. Some of it was already sold.")
        for iid, q in need.items():
            con.execute("UPDATE items SET stock=round(stock-?,3) WHERE id=?", (q, iid))
            con.execute("INSERT INTO stock_moves(item_id,qty,reason,ref,note,created_at) VALUES (?,?,?,?,?,?)",
                        (iid, -r3(q), "PURCHASE_CANCEL", p["number"], "Purchase cancelled", now_iso()))
        con.execute("UPDATE purchases SET status='CANCELLED', cancelled_at=? WHERE id=?", (now_iso(), pid))
        return get_purchase(con, pid)


# ---------------------------------------------------------------- quotations
class QuoteIn(BaseModel):
    customer_id: int | None = None
    customer_name: str = Field(default="", max_length=80)
    customer_phone: str = Field(default="", max_length=20)
    lines: list[LineIn] = Field(min_length=1, max_length=60)
    discount: float = Field(default=0, ge=0, le=MAX_MONEY)
    valid_days: int = Field(default=15, ge=1, le=90)
    note: str = Field(default="", max_length=200)

    @field_validator("customer_name", "note")
    @classmethod
    def _clean(cls, v):
        return clean_text(v)

    @field_validator("customer_phone")
    @classmethod
    def _phone(cls, v):
        v = clean_text(v)
        return normalize_phone(v) if v else ""


def get_quote(con, qid: int) -> dict:
    q = con.execute("SELECT * FROM quotes WHERE id=?", (qid,)).fetchone()
    if not q:
        raise HTTPException(404, "Quotation not found")
    d = dict(q)
    d["number"] = quote_number(d["id"])
    d["expired"] = d["status"] == "OPEN" and d["valid_until"] < today().isoformat()
    d["bill_number"] = bill_number(d["bill_id"]) if d["bill_id"] else ""
    d["lines"] = [dict(x) for x in con.execute("SELECT * FROM quote_lines WHERE quote_id=? ORDER BY id", (qid,))]
    return d


@app.post("/api/quotes", status_code=201, dependencies=USER)
def quote_create(body: QuoteIn):
    with db() as con:
        con.execute("BEGIN IMMEDIATE")
        cust = None
        if body.customer_id is not None:
            cust = con.execute("SELECT * FROM customers WHERE id=?", (body.customer_id,)).fetchone()
            if not cust:
                raise HTTPException(404, "Customer not found")
        items, _ = load_items(con, body.lines)
        special = ({r["item_id"]: r["price"] for r in con.execute("SELECT item_id, price FROM customer_prices WHERE customer_id=?", (cust["id"],))}
                   if cust else {})
        lines, t = price_lines(items, body.lines, body.discount, special)
        d = today()
        cur = con.execute(
            """INSERT INTO quotes(customer_id,customer_name,customer_phone,quote_date,valid_until,subtotal,discount,total,taxable,gst,note,created_at)
               VALUES (?,?,?,?,?,?,?,?,?,?,?,?)""",
            (cust["id"] if cust else None, cust["name"] if cust else body.customer_name, cust["phone"] if cust else body.customer_phone,
             d.isoformat(), (d + timedelta(days=body.valid_days)).isoformat(), t["subtotal"], t["discount"], t["total"],
             t["taxable"], t["gst"], body.note, now_iso()))
        qid = cur.lastrowid
        for x in lines:
            it = x["it"]
            con.execute(
                """INSERT INTO quote_lines(quote_id,item_id,name,spec,brand,unit,qty,rate,gst_rate,hsn,line_total,taxable,gst)
                   VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (qid, it["id"], it["name"], it["spec"], it["brand"], it["unit"], x["qty"], x["rate"], it["gst_rate"], it["hsn"],
                 x["total"], x["taxable"], x["gst"]))
        out = get_quote(con, qid)
        out["shop"] = get_settings(con)
        return out


@app.get("/api/quotes", dependencies=USER)
def quotes_list(q: str = "", status: str = "", limit: int = 200):
    sql = "SELECT * FROM quotes WHERE 1=1"
    args: list = []
    if status:
        if status not in ("OPEN", "CONVERTED", "CANCELLED"):
            raise HTTPException(422, "Unknown status")
        sql += " AND status=?"
        args.append(status)
    for word in clean_text(q).lower().split()[:4]:
        sql += " AND lower(customer_name||' '||customer_phone||' qt-'||substr('00000'||id,-5)) LIKE ?"
        args.append(f"%{word}%")
    sql += " ORDER BY id DESC LIMIT ?"
    args.append(max(1, min(limit, 500)))
    with db() as con:
        out = []
        for r in con.execute(sql, args):
            d = dict(r)
            d["number"] = quote_number(d["id"])
            d["expired"] = d["status"] == "OPEN" and d["valid_until"] < today().isoformat()
            out.append(d)
        return out


@app.get("/api/quotes/{qid}", dependencies=USER)
def quote_get(qid: int):
    with db() as con:
        out = get_quote(con, qid)
        out["shop"] = get_settings(con)
        return out


@app.post("/api/quotes/{qid}/cancel", dependencies=OWN)
def quote_cancel(qid: int):
    with db() as con:
        con.execute("BEGIN IMMEDIATE")
        q = get_quote(con, qid)
        if q["status"] != "OPEN":
            raise HTTPException(409, "Only an open quotation can be cancelled")
        con.execute("UPDATE quotes SET status='CANCELLED' WHERE id=?", (qid,))
        return get_quote(con, qid)


# ------------------------------------------------------------------ reports
def date_range(date_from: str, date_to: str) -> tuple[str, str]:
    """Defaults to this month so far."""
    t = today()
    try:
        a = date.fromisoformat(date_from) if date_from else t.replace(day=1)
        b = date.fromisoformat(date_to) if date_to else t
    except ValueError:
        raise HTTPException(422, "Dates must look like 2026-12-31")
    if a > b:
        raise HTTPException(422, "The start date is after the end date")
    if (b - a).days > 800:
        raise HTTPException(422, "Choose a period of at most about two years")
    return a.isoformat(), b.isoformat()


@app.get("/api/reports/profit", dependencies=OWN)
def report_profit(date_from: str = "", date_to: str = ""):
    """Sold value minus what the goods cost. Selling and buying prices both include GST, so this is the simple margin;
    the 'excluding GST' figure is for shops that claim GST credit on their purchases."""
    a, b = date_range(date_from, date_to)
    with db() as con:
        sold = con.execute(
            """SELECT bl.item_id, bl.name, bl.spec, bl.qty, bl.cost, bl.taxable, bl.gst, bl.gst_rate, COALESCE(i.category,'') AS category
               FROM bill_lines bl JOIN bills bi ON bi.id=bl.bill_id LEFT JOIN items i ON i.id=bl.item_id
               WHERE bi.status='ACTIVE' AND bi.bill_date BETWEEN ? AND ?""", (a, b)).fetchall()
        back = con.execute(
            """SELECT l.item_id, l.name, l.spec, l.qty, l.cost, l.taxable, l.gst, l.gst_rate, l.restock, COALESCE(i.category,'') AS category
               FROM credit_note_lines l JOIN credit_notes n ON n.id=l.note_id LEFT JOIN items i ON i.id=l.item_id
               WHERE n.note_date BETWEEN ? AND ?""", (a, b)).fetchall()
        n_bills = con.execute("SELECT COUNT(*) c FROM bills WHERE status='ACTIVE' AND bill_date BETWEEN ? AND ?", (a, b)).fetchone()["c"]
    rev = cost = rev_ex = cost_ex = 0.0
    no_cost = 0
    cats: dict[str, dict] = {}
    items: dict[int, dict] = {}

    def add(r, sign: int, restock: bool):
        nonlocal rev, cost, rev_ex, cost_ex
        value = r["taxable"] + r["gst"]
        line_cost = r["cost"] * r["qty"]
        line_cost_ex = line_cost / (1 + r["gst_rate"] / 100)
        if sign > 0 or restock:             # a sale costs money; a restocked return gives that cost back; a damaged return does not
            c, cx = sign * line_cost, sign * line_cost_ex
        else:
            c = cx = 0.0
        rev += sign * value
        rev_ex += sign * r["taxable"]
        cost += c
        cost_ex += cx
        for bucket, key in ((cats, r["category"] or "Other"), (items, r["item_id"])):
            e = bucket.setdefault(key, {"name": key if bucket is cats else " ".join(x for x in (r["name"], r["spec"]) if x),
                                        "qty": 0.0, "revenue": 0.0, "cost": 0.0})
            e["qty"] += sign * r["qty"]
            e["revenue"] += sign * value
            e["cost"] += c

    for r in sold:
        if r["cost"] <= 0:
            no_cost += 1
        add(r, +1, True)
    for r in back:
        add(r, -1, bool(r["restock"]))
    fin = lambda e: {**e, "qty": r3(e["qty"]), "revenue": r2(e["revenue"]), "cost": r2(e["cost"]), "profit": r2(e["revenue"] - e["cost"])}   # noqa: E731
    profit = r2(rev - cost)
    return {
        "from": a, "to": b, "bills": n_bills, "revenue": r2(rev), "cost": r2(cost), "profit": profit,
        "margin_pct": round(profit / rev * 100, 1) if rev > 0 else 0,
        "revenue_ex_gst": r2(rev_ex), "profit_ex_gst": r2(rev_ex - cost_ex),
        "returns": r2(sum(r["taxable"] + r["gst"] for r in back)),
        "no_cost_lines": no_cost,
        "by_category": sorted((fin(e) for e in cats.values()), key=lambda e: -e["profit"]),
        "top_items": sorted((fin(e) for e in items.values()), key=lambda e: -e["profit"])[:10],
    }


def gst_report(con, a: str, b: str) -> dict:
    split = lambda g: (r2(g / 2), r2(g - r2(g / 2)))                              # noqa: E731  (CGST, SGST - same-state sale assumed)

    def by_rate(rows):
        agg: dict[float, dict] = {}
        for r in rows:
            e = agg.setdefault(r["gst_rate"], {"rate": r["gst_rate"], "taxable": 0.0, "gst": 0.0})
            e["taxable"] += r["taxable"]
            e["gst"] += r["gst"]
        out = []
        for k in sorted(agg):
            e = agg[k]
            c, s = split(e["gst"])
            out.append({"rate": k, "taxable": r2(e["taxable"]), "cgst": c, "sgst": s, "gst": r2(e["gst"]),
                        "value": r2(e["taxable"] + e["gst"])})
        return out

    sales = con.execute("SELECT bl.* FROM bill_lines bl JOIN bills bi ON bi.id=bl.bill_id "
                        "WHERE bi.status='ACTIVE' AND bi.bill_date BETWEEN ? AND ?", (a, b)).fetchall()
    rets = con.execute("SELECT l.* FROM credit_note_lines l JOIN credit_notes n ON n.id=l.note_id "
                       "WHERE n.note_date BETWEEN ? AND ?", (a, b)).fetchall()
    purch = con.execute("SELECT pl.* FROM purchase_lines pl JOIN purchases p ON p.id=pl.purchase_id "
                        "WHERE p.status='ACTIVE' AND p.purchase_date BETWEEN ? AND ?", (a, b)).fetchall()
    hsn: dict[tuple, dict] = {}
    for rows, sign in ((sales, 1), (rets, -1)):
        for r in rows:
            e = hsn.setdefault((r["hsn"] or "-", r["unit"], r["gst_rate"]),
                               {"hsn": r["hsn"] or "-", "unit": r["unit"], "rate": r["gst_rate"], "qty": 0.0, "taxable": 0.0, "gst": 0.0})
            e["qty"] += sign * r["qty"]
            e["taxable"] += sign * r["taxable"]
            e["gst"] += sign * r["gst"]
    hsn_rows = [{**e, "qty": r3(e["qty"]), "taxable": r2(e["taxable"]), "gst": r2(e["gst"]), "value": r2(e["taxable"] + e["gst"])}
                for e in sorted(hsn.values(), key=lambda e: (e["hsn"], e["rate"]))]
    b2b = [dict(r, number=bill_number(r["id"])) for r in con.execute(
        "SELECT id, bill_date, customer_name, customer_gstin, taxable, gst, total FROM bills "
        "WHERE status='ACTIVE' AND customer_gstin!='' AND bill_date BETWEEN ? AND ? ORDER BY id", (a, b))]
    b2b_cn = [dict(r, number=credit_number(r["id"]), bill_number=bill_number(r["bill_id"])) for r in con.execute(
        "SELECT id, bill_id, note_date, customer_name, customer_gstin, taxable, gst, total FROM credit_notes "
        "WHERE customer_gstin!='' AND note_date BETWEEN ? AND ? ORDER BY id", (a, b))]
    s_rate, r_rate, p_rate = by_rate(sales), by_rate(rets), by_rate(purch)
    out_tax = r2(sum(x["gst"] for x in s_rate) - sum(x["gst"] for x in r_rate))
    in_tax = r2(sum(x["gst"] for x in p_rate))
    return {
        "from": a, "to": b, "sales_by_rate": s_rate, "returns_by_rate": r_rate, "purchases_by_rate": p_rate, "hsn": hsn_rows,
        "b2b": b2b, "b2b_credit_notes": b2b_cn,
        "sales_taxable": r2(sum(x["taxable"] for x in s_rate) - sum(x["taxable"] for x in r_rate)),
        "output_tax": out_tax, "input_tax": in_tax, "net_tax": r2(out_tax - in_tax),
    }


@app.get("/api/reports/gst", dependencies=OWN)
def report_gst(date_from: str = "", date_to: str = ""):
    a, b = date_range(date_from, date_to)
    with db() as con:
        return gst_report(con, a, b)


@app.get("/api/reports/gst.xlsx", dependencies=OWN)
def report_gst_xlsx(date_from: str = "", date_to: str = ""):
    a, b = date_range(date_from, date_to)
    with db() as con:
        g = gst_report(con, a, b)
        shop = get_settings(con)
    rate_hdr = ["GST rate %", "Taxable value", "CGST", "SGST", "Total GST", "Invoice value"]
    rate_rows = lambda rows: [[x["rate"], x["taxable"], x["cgst"], x["sgst"], x["gst"], x["value"]] for x in rows]    # noqa: E731
    sheets = [
        ("Summary", [[shop["name"]], [f"GST summary {a} to {b}"], [f"GSTIN: {shop['gstin'] or '-'}"], [],
                     ["Taxable sales (after returns)", g["sales_taxable"]], ["GST collected on sales (after returns)", g["output_tax"]],
                     ["GST paid on purchases (input)", g["input_tax"]], ["Net GST payable (collected - paid)", g["net_tax"]], [],
                     ["Assumes every sale is within your own state (GST split half CGST, half SGST). Share with your accountant; this is a summary, not a return."]]),
        ("Sales by rate", [rate_hdr] + rate_rows(g["sales_by_rate"])),
        ("Returns by rate", [rate_hdr] + rate_rows(g["returns_by_rate"])),
        ("Purchases by rate", [rate_hdr] + rate_rows(g["purchases_by_rate"])),
        ("HSN summary", [["HSN", "Unit", "GST rate %", "Quantity", "Taxable value", "GST", "Value"]] +
         [[x["hsn"], x["unit"], x["rate"], x["qty"], x["taxable"], x["gst"], x["value"]] for x in g["hsn"]]),
        ("B2B invoices", [["Invoice", "Date", "Customer", "GSTIN", "Taxable value", "GST", "Invoice value"]] +
         [[x["number"], x["bill_date"], x["customer_name"], x["customer_gstin"], x["taxable"], x["gst"], x["total"]] for x in g["b2b"]]),
        ("B2B credit notes", [["Credit note", "Against invoice", "Date", "Customer", "GSTIN", "Taxable value", "GST", "Value"]] +
         [[x["number"], x["bill_number"], x["note_date"], x["customer_name"], x["customer_gstin"], x["taxable"], x["gst"], x["total"]]
          for x in g["b2b_credit_notes"]]),
    ]
    return Response(write_xlsx(sheets), media_type=XLSX_TYPE,
                    headers={"Content-Disposition": f'attachment; filename="gst-summary-{a}-to-{b}.xlsx"'})


# ------------------------------------------------------------------- export
XLSX_TYPE = "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet"
_BAD_XML = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\ud800-\udfff\ufffe\uffff]")


def _col_letter(i: int) -> str:
    s = ""
    i += 1
    while i:
        i, rem = divmod(i - 1, 26)
        s = chr(65 + rem) + s
    return s


def write_xlsx(sheets: list[tuple[str, list[list]]]) -> bytes:
    """A small .xlsx writer (no extra package). Text is stored as text, so '=1+1' stays text and never runs as a formula."""
    names: list[str] = []
    for n, _ in sheets:
        n = re.sub(r"[\[\]:*?/\\]", " ", n).strip()[:31] or "Sheet"
        base, k = n, 2
        while n.lower() in (x.lower() for x in names):
            n = f"{base[:28]} {k}"
            k += 1
        names.append(n)
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("[Content_Types].xml",
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                   '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
                   '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
                   '<Default Extension="xml" ContentType="application/xml"/>'
                   '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
                   + "".join(f'<Override PartName="/xl/worksheets/sheet{i + 1}.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>'
                             for i in range(len(sheets))) + "</Types>")
        z.writestr("_rels/.rels",
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                   '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                   '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/>'
                   "</Relationships>")
        z.writestr("xl/workbook.xml",
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                   '<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
                   'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"><sheets>'
                   + "".join(f'<sheet name="{xml_escape(n, {chr(34): "&quot;"})}" sheetId="{i + 1}" r:id="rId{i + 1}"/>' for i, n in enumerate(names))
                   + "</sheets></workbook>")
        z.writestr("xl/_rels/workbook.xml.rels",
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                   '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                   + "".join(f'<Relationship Id="rId{i + 1}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" '
                             f'Target="worksheets/sheet{i + 1}.xml"/>' for i in range(len(sheets))) + "</Relationships>")
        for i, (_, rows) in enumerate(sheets):
            parts = ['<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                     '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main"><sheetData>']
            for ri, row in enumerate(rows, 1):
                cells = []
                for ci, v in enumerate(row):
                    ref = f"{_col_letter(ci)}{ri}"
                    if v is None or v == "":
                        continue
                    if isinstance(v, bool):
                        v = "Yes" if v else "No"
                    if isinstance(v, (int, float)):
                        cells.append(f'<c r="{ref}"><v>{repr(float(v)) if isinstance(v, float) else v}</v></c>')
                    else:
                        txt = xml_escape(_BAD_XML.sub("", str(v)))
                        cells.append(f'<c r="{ref}" t="inlineStr"><is><t xml:space="preserve">{txt}</t></is></c>')
                parts.append(f'<row r="{ri}">{"".join(cells)}</row>')
            parts.append("</sheetData></worksheet>")
            z.writestr(f"xl/worksheets/sheet{i + 1}.xml", "".join(parts))
    return buf.getvalue()


def _sheet(con, sql: str, args: tuple = ()) -> list[list]:
    cur = con.execute(sql, args)
    return [[c[0] for c in cur.description]] + [list(r) for r in cur.fetchall()]


@app.get("/api/export/data.xlsx", dependencies=OWN)
def export_data():
    """Everything in the shop as one Excel file - items, customers, bills, payments, purchases and so on."""
    with db() as con:
        sheets = [
            ("Items", _sheet(con, "SELECT id, name, spec, brand, category, unit, sell_price, cost_price, gst_rate, hsn, warranty_months, "
                                  "low_stock, stock, barcode, active FROM items ORDER BY id")),
            ("Customers", _sheet(con, f"SELECT c.id, c.name, c.phone, c.kind, c.address, c.gstin, c.notes, c.opening_balance, "
                                      f"{balance_sql()} AS balance_now FROM customers c ORDER BY c.id")),
            ("Bills", _sheet(con, "SELECT id, bill_date, customer_name, customer_phone, customer_gstin, subtotal, discount, total, taxable, gst, "
                                  "paid, mode, status, note FROM bills ORDER BY id")),
            ("Bill lines", _sheet(con, "SELECT bill_id, name, spec, brand, unit, qty, rate, gst_rate, hsn, line_total, taxable, gst, serial, "
                                       "warranty_until, cost FROM bill_lines ORDER BY id")),
            ("Customer payments", _sheet(con, "SELECT p.paid_on, c.name AS customer, p.amount, p.mode, p.note, p.bill_id "
                                             "FROM payments p JOIN customers c ON c.id=p.customer_id ORDER BY p.id")),
            ("Credit notes", _sheet(con, "SELECT id, bill_id, note_date, customer_name, total, taxable, gst, refund, mode, reason FROM credit_notes ORDER BY id")),
            ("Suppliers", _sheet(con, f"SELECT s.id, s.name, s.phone, s.gstin, s.address, s.opening_balance, {supplier_balance_sql()} AS balance_now "
                                      f"FROM suppliers s ORDER BY s.id")),
            ("Purchases", _sheet(con, "SELECT p.id, p.purchase_date, s.name AS supplier, p.invoice_no, p.total, p.taxable, p.gst, p.paid, p.status "
                                      "FROM purchases p JOIN suppliers s ON s.id=p.supplier_id ORDER BY p.id")),
            ("Purchase lines", _sheet(con, "SELECT purchase_id, name, spec, brand, unit, qty, rate, gst_rate, line_total FROM purchase_lines ORDER BY id")),
            ("Supplier payments", _sheet(con, "SELECT x.paid_on, s.name AS supplier, x.amount, x.mode, x.note FROM supplier_payments x "
                                             "JOIN suppliers s ON s.id=x.supplier_id ORDER BY x.id")),
            ("Quotations", _sheet(con, "SELECT id, quote_date, valid_until, customer_name, customer_phone, total, status, bill_id FROM quotes ORDER BY id")),
        ]
    return Response(write_xlsx(sheets), media_type=XLSX_TYPE,
                    headers={"Content-Disposition": f'attachment; filename="shop-data-{today().isoformat()}.xlsx"'})


@app.get("/api/export/backup.db", dependencies=OWN)
def export_backup():
    """A consistent copy of the whole database file (safe to take while the shop is working)."""
    fd, path = tempfile.mkstemp(suffix=".db")
    os.close(fd)
    try:
        src, dst = sqlite3.connect(DB_PATH, timeout=10), sqlite3.connect(path)
        try:
            src.backup(dst)
        finally:
            dst.close()
            src.close()
    except BaseException:
        os.remove(path)
        raise
    return FileResponse(path, media_type="application/octet-stream", filename=f"electrical-backup-{today().isoformat()}.db",
                        background=BackgroundTask(os.remove, path))


# ---------------------------------------------------------- public price list
@app.get("/api/public/catalog")
def public_catalog(request: Request):
    """What a customer may see: names, sizes, brands and selling prices. Never buying prices or stock counts."""
    rate_limit("public", client_ip(request), limit=60, window=60)
    with db() as con:
        st = get_settings(con)
        if not st["public_catalog"]:
            raise HTTPException(404, "This page is not available")
        rows = con.execute("SELECT name, spec, brand, category, unit, sell_price, (stock>0) AS in_stock FROM items "
                           "WHERE active=1 ORDER BY category, name, spec LIMIT 3000").fetchall()
    return {"shop": {k: st[k] for k in ("name", "phone", "address")},
            "items": [dict(r, in_stock=bool(r["in_stock"])) for r in rows]}


# ------------------------------------------------------- daily digest (Telegram)
_digest_lock = threading.Lock()


def money_text(v: float) -> str:
    return f"Rs {v:,.0f}"


def day_figures(con, day: str) -> dict:
    one = lambda sql, *a: con.execute(sql, a).fetchone()[0]                                  # noqa: E731
    sales = one("SELECT COALESCE(SUM(total),0) FROM bills WHERE status='ACTIVE' AND bill_date=?", day)
    n = one("SELECT COUNT(*) FROM bills WHERE status='ACTIVE' AND bill_date=?", day)
    ret = one("SELECT COALESCE(SUM(total),0) FROM credit_notes WHERE note_date=?", day)
    got = (one("SELECT COALESCE(SUM(amount),0) FROM payments WHERE paid_on=?", day)
           + one("SELECT COALESCE(SUM(paid),0) FROM bills WHERE status='ACTIVE' AND customer_id IS NULL AND bill_date=?", day)
           - one("SELECT COALESCE(SUM(refund),0) FROM credit_notes WHERE note_date=?", day))
    return {"sales": r2(sales - ret), "bills": n, "returns": r2(ret), "collected": r2(got)}


def digest_text() -> str:
    # an evening digest talks about today; a morning one talks about yesterday
    day = today() if DIGEST_HOUR >= 16 else today() - timedelta(days=1)
    with db() as con:
        shop = get_settings(con)["name"]
        f = day_figures(con, day.isoformat())
    s = summary()
    label = "Today" if day == today() else "Yesterday"
    lines = [f"{shop} - {day.strftime('%d %b %Y')}",
             f"{label}: sales {money_text(f['sales'])} in {f['bills']} bills" + (f" (returns {money_text(f['returns'])} already taken off)" if f["returns"] else ""),
             f"Money received {label.lower()}: {money_text(f['collected'])}",
             f"Customers owe you: {money_text(s['outstanding'])} ({s['owing_count']} people)"]
    lines += [f"   {d['name']}: {money_text(d['balance'])}" for d in s["dues"][:3]]
    if s["payable"] > 0:
        lines.append(f"You owe suppliers: {money_text(s['payable'])}")
    if s["low_count"]:
        lines.append(f"Low stock ({s['low_count']}): " + ", ".join(" ".join(x for x in (i["name"], i["spec"]) if x) for i in s["low"][:5]))
    return "\n".join(lines)


def send_telegram(text: str) -> None:
    if not (TELEGRAM_TOKEN and TELEGRAM_CHAT):
        raise RuntimeError("Telegram is not set up")
    req = urllib.request.Request(f"{TELEGRAM_API}/bot{TELEGRAM_TOKEN}/sendMessage", method="POST",
                                 data=json.dumps({"chat_id": TELEGRAM_CHAT, "text": text}).encode(),
                                 headers={"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            ok = json.loads(resp.read().decode("utf-8", "replace")).get("ok")
    except urllib.error.HTTPError as e:                      # never put the URL in the message - it contains the bot token
        raise RuntimeError(f"Telegram refused the message (code {e.code}). Check the bot token and chat id.")
    except Exception as e:
        raise RuntimeError(f"Could not reach Telegram ({type(e).__name__})")
    if not ok:
        raise RuntimeError("Telegram did not accept the message")


def digest_once() -> bool:
    """Send today's digest if it is time and it has not been sent yet. Safe to call from several processes."""
    if not (TELEGRAM_TOKEN and TELEGRAM_CHAT):
        return False
    with _digest_lock:
        stamp = today().isoformat()
        if datetime.now(IST).hour < DIGEST_HOUR:
            return False
        with db() as con:
            con.execute("BEGIN IMMEDIATE")
            prev = meta_get(con, "last_digest")
            if prev == stamp:
                return False
            meta_set(con, "last_digest", stamp)              # claim the slot first so a second process does not also send
        try:
            send_telegram(digest_text())
        except Exception:
            with db() as con:
                meta_set(con, "last_digest", prev)
            raise
        return True


def _digest_loop():
    wait = 60
    while True:
        time.sleep(wait)
        try:
            digest_once()
            wait = 60
        except Exception as e:
            print("digest failed:", e)
            wait = 900                                       # try again in 15 minutes


@app.post("/api/owner/digest/test", dependencies=OWN)
def digest_test():
    if not (TELEGRAM_TOKEN and TELEGRAM_CHAT):
        raise HTTPException(409, "Telegram is not set up. Add ELEC_TELEGRAM_TOKEN and ELEC_TELEGRAM_CHAT.")
    try:
        send_telegram(digest_text())
    except RuntimeError as e:
        raise HTTPException(502, str(e))
    return {"ok": True}


if TELEGRAM_TOKEN and TELEGRAM_CHAT:
    threading.Thread(target=_digest_loop, daemon=True, name="digest").start()


# ------------------------------------------------------------------ pages
STATIC = BASE / "static"


@app.get("/", include_in_schema=False)
def page_owner():
    return FileResponse(STATIC / "owner.html", headers={"Cache-Control": "no-store"})


@app.get("/invoice/{bill_id}", include_in_schema=False)
def page_invoice(bill_id: int):
    return FileResponse(STATIC / "invoice.html", headers={"Cache-Control": "no-store"})


@app.get("/doc/{kind}/{doc_id}", include_in_schema=False)
def page_doc(kind: str, doc_id: int):
    if kind not in ("creditnote", "quote"):
        raise HTTPException(404, "Not found")
    return FileResponse(STATIC / "doc.html", headers={"Cache-Control": "no-store"})


@app.get("/shop", include_in_schema=False)
def page_shop():
    return FileResponse(STATIC / "shop.html", headers={"Cache-Control": "no-store"})


@app.get("/healthz", include_in_schema=False)
def healthz():
    return {"ok": True}
