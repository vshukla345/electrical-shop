"""Mini-ERP for an electrical goods / automation shop.

FastAPI + SQLite. One owner (password protected) works on "/":
  * Stock       - items with spec and brand (wire 1.5 sq mm, MCB 16A ...), low-stock alerts, stock in/out history
  * Billing     - counter bill with GST included in the price, stock goes down automatically
  * Khata       - credit customers (electricians, contractors): what they owe, payments, WhatsApp reminder
  * Warranty    - find a sold product by serial number or customer phone and see if it is still covered

Prices are GST-inclusive (MRP style). The invoice shows the taxable value and the GST inside the price.
Nothing here files GST returns - check the invoice format with your accountant.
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
import time
import zipfile
import xml.etree.ElementTree as ET
from collections import defaultdict, deque
from contextlib import contextmanager
from datetime import date, datetime, timedelta, timezone
from pathlib import Path
from typing import Literal

from fastapi import Cookie, Depends, FastAPI, HTTPException, Request, Response
from fastapi.responses import FileResponse
from pydantic import BaseModel, Field, ValidationError, field_validator

BASE = Path(__file__).parent
DB_PATH = os.environ.get("ELEC_DB", str(BASE / "electrical.db"))
OWNER_PASSWORD = os.environ.get("ELEC_OWNER_PASSWORD", "elec12345")
ENV_NAME = os.environ.get("ELEC_NAME", "").strip()
ENV_PHONE = os.environ.get("ELEC_PHONE", "").strip()
ENV_ADDRESS = os.environ.get("ELEC_ADDRESS", "").strip()
ENV_GSTIN = os.environ.get("ELEC_GSTIN", "").strip().upper()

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
    }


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
                ("customers", "opening_balance", "REAL NOT NULL DEFAULT 0")):
            if col not in [r["name"] for r in con.execute(f"PRAGMA table_info({table})")]:
                con.execute(f"ALTER TABLE {table} ADD COLUMN {col} {ddl}")
        if not meta_get(con, "name") and ENV_NAME:
            meta_set(con, "name", ENV_NAME)


init_db()


# ------------------------------------------------------------ owner auth
def owner_token() -> str:
    return hmac.new(OWNER_PASSWORD.encode(), b"elec-owner", hashlib.sha256).hexdigest()


def require_owner(owner: str | None = Cookie(default=None)):
    if not owner or not hmac.compare_digest(owner, owner_token()):
        raise HTTPException(401, "Owner login required")


OWN = [Depends(require_owner)]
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
    return (f"({alias}.opening_balance + COALESCE((SELECT SUM(total) FROM bills b WHERE b.customer_id={alias}.id AND b.status='ACTIVE'),0)"
            f" - COALESCE((SELECT SUM(amount) FROM payments p WHERE p.customer_id={alias}.id),0))")


def item_view(r) -> dict:
    d = dict(r)
    d["active"] = bool(d["active"])
    d["low"] = d["stock"] <= d["low_stock"] and d["low_stock"] > 0
    d["out"] = d["stock"] <= 0
    return d


def customer_view(r) -> dict:
    d = dict(r)
    d["balance"] = r2(d.get("balance") or 0)
    return d


def bill_number(bill_id: int) -> str:
    return f"INV-{bill_id:05d}"


def get_bill(con, bill_id: int) -> dict:
    b = con.execute("SELECT * FROM bills WHERE id=?", (bill_id,)).fetchone()
    if not b:
        raise HTTPException(404, "Bill not found")
    d = dict(b)
    d["number"] = bill_number(d["id"])
    d["balance"] = r2(d["total"] - d["paid"]) if d["status"] == "ACTIVE" else 0
    d["lines"] = [dict(x) for x in con.execute("SELECT * FROM bill_lines WHERE bill_id=? ORDER BY id", (bill_id,))]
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
    parent_id: int | None = None                       # this item is cut from a bigger pack (a coil -> metres)
    parent_qty: float = Field(default=0, ge=0, le=100_000)   # how many of THIS item one pack holds

    @field_validator("name", "spec", "brand", "category")
    @classmethod
    def _clean(cls, v):
        return clean_text(v)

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
    if not hmac.compare_digest(body.password, OWNER_PASSWORD):
        raise HTTPException(401, "Wrong password")
    response.set_cookie("owner", owner_token(), httponly=True, samesite="lax",
                        secure=request.url.scheme == "https", max_age=60 * 60 * 24 * 30)
    return {"ok": True}


@app.post("/api/owner/logout")
def logout(response: Response):
    response.delete_cookie("owner")
    return {"ok": True}


@app.get("/api/owner/me", dependencies=OWN)
def me():
    with db() as con:
        return {"ok": True, "settings": get_settings(con), "units": UNITS, "gst_rates": GST_RATES, "modes": MODES}


@app.get("/api/owner/settings", dependencies=OWN)
def settings_get():
    with db() as con:
        return get_settings(con)


@app.post("/api/owner/settings", dependencies=OWN)
def settings_set(body: SettingsIn):
    with db() as con:
        for k in ("name", "phone", "address", "gstin", "footer", "dues_text"):
            meta_set(con, k, getattr(body, k))
        return get_settings(con)


# ------------------------------------------------------------------ items
@app.get("/api/items", dependencies=OWN)
def items_list(q: str = "", low: bool = False, include_inactive: bool = False):
    sql = "SELECT * FROM items WHERE 1=1"
    args: list = []
    if not include_inactive:
        sql += " AND active=1"
    if low:
        sql += " AND low_stock>0 AND stock<=low_stock"
    for word in clean_text(q).lower().split()[:5]:
        sql += " AND (lower(name||' '||spec||' '||brand||' '||category||' '||hsn) LIKE ?)"
        args.append(f"%{word}%")
    sql += " ORDER BY category, name, spec LIMIT 5000"
    with db() as con:
        return [item_view(r) for r in con.execute(sql, args)]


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
                                 low_stock,stock,active,created_at,parent_id,parent_qty)
               VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
            (body.name, body.spec, body.brand, body.category, body.unit, r2(body.sell_price), r2(body.cost_price),
             body.gst_rate, body.hsn, body.warranty_months, r3(body.low_stock), r3(body.opening_stock),
             1 if body.active else 0, now_iso(), body.parent_id, r3(body.parent_qty) if body.parent_id else 0))
    except sqlite3.IntegrityError:
        raise HTTPException(409, "This item (same name, spec and brand) already exists")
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
                          warranty_months=?,low_stock=?,active=?,parent_id=?,parent_qty=? WHERE id=?""",
                (body.name, body.spec, body.brand, body.category, body.unit, r2(body.sell_price), r2(body.cost_price),
                 body.gst_rate, body.hsn, body.warranty_months, r3(body.low_stock), 1 if body.active else 0,
                 body.parent_id, pq, item_id))
        except sqlite3.IntegrityError:
            raise HTTPException(409, "Another item with the same name, spec and brand already exists")
        return item_view(con.execute("SELECT * FROM items WHERE id=?", (item_id,)).fetchone())


@app.delete("/api/items/{item_id}", dependencies=OWN)
def item_delete(item_id: int):
    with db() as con:
        if not con.execute("SELECT 1 FROM items WHERE id=?", (item_id,)).fetchone():
            raise HTTPException(404, "Item not found")
        if con.execute("SELECT 1 FROM bill_lines WHERE item_id=? LIMIT 1", (item_id,)).fetchone():
            raise HTTPException(409, "This item was sold before, so it cannot be deleted. Mark it inactive instead.")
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
        con.execute("UPDATE items SET stock=? WHERE id=?", (r3(parent["stock"] - body.packs), parent["id"]))
        con.execute("UPDATE items SET stock=? WHERE id=?", (r3(child["stock"] + added), item_id))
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
@app.get("/api/customers", dependencies=OWN)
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


@app.post("/api/customers", status_code=201, dependencies=OWN)
def customer_create(body: CustomerIn):
    with db() as con:
        try:
            cur = con.execute("INSERT INTO customers(name,phone,kind,address,gstin,notes,created_at,opening_balance) VALUES (?,?,?,?,?,?,?,?)",
                              (body.name, body.phone, body.kind, body.address, body.gstin, body.notes, now_iso(), r2(body.opening_balance)))
        except sqlite3.IntegrityError:
            raise HTTPException(409, "A customer with this mobile number already exists")
        r = con.execute(f"SELECT c.*, {balance_sql()} AS balance FROM customers c WHERE id=?", (cur.lastrowid,)).fetchone()
        return customer_view(r)


@app.get("/api/customers/{cid}", dependencies=OWN)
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
        if (cu["opening_balance"] or con.execute("SELECT 1 FROM bills WHERE customer_id=? LIMIT 1", (cid,)).fetchone()
                or con.execute("SELECT 1 FROM payments WHERE customer_id=? LIMIT 1", (cid,)).fetchone()):
            raise HTTPException(409, "This customer has bills, payments or an old balance, so the record must be kept")
        con.execute("DELETE FROM customers WHERE id=?", (cid,))
        return {"ok": True}


@app.post("/api/customers/{cid}/payments", status_code=201, dependencies=OWN)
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


# ------------------------------------------------------------------ bills
@app.post("/api/bills", status_code=201, dependencies=OWN)
def bill_create(body: BillIn):
    with db() as con:
        con.execute("BEGIN IMMEDIATE")                        # one bill at a time, so stock cannot be sold twice
        cust = None
        if body.customer_id is not None:
            cust = con.execute("SELECT * FROM customers WHERE id=?", (body.customer_id,)).fetchone()
            if not cust:
                raise HTTPException(404, "Customer not found")

        # load items and check stock (the same item may appear on several lines)
        need: dict[int, float] = defaultdict(float)
        items: dict[int, sqlite3.Row] = {}
        for ln in body.lines:
            it = items.get(ln.item_id) or con.execute("SELECT * FROM items WHERE id=?", (ln.item_id,)).fetchone()
            if not it:
                raise HTTPException(404, f"Item {ln.item_id} not found")
            if not it["active"]:
                raise HTTPException(409, f"{it['name']} is marked inactive")
            if it["unit"] in WHOLE_UNITS and ln.qty != int(ln.qty):
                raise HTTPException(422, f"{it['name']} is sold in '{it['unit']}' - use a whole number")
            items[ln.item_id] = it
            need[ln.item_id] += ln.qty
        for iid, q in need.items():
            if r3(q) > r3(items[iid]["stock"]):
                it = items[iid]
                label = " ".join(x for x in (it["name"], it["spec"]) if x)
                raise HTTPException(409, f"Only {it['stock']:g} {it['unit']} of {label} in stock")

        lines = []
        for ln in body.lines:
            it = items[ln.item_id]
            rate = r2(ln.rate if ln.rate is not None else it["sell_price"])
            lines.append({"it": it, "qty": r3(ln.qty), "rate": rate, "serial": ln.serial, "total": r2(ln.qty * rate)})
        subtotal = r2(sum(x["total"] for x in lines))
        discount = r2(body.discount)
        if discount > subtotal:
            raise HTTPException(422, "Discount is more than the bill amount")
        total = r2(subtotal - discount)

        # spread the discount over the lines so GST is worked out on what the customer really pays
        given = 0.0
        for i, x in enumerate(lines):
            share = r2(discount - given) if i == len(lines) - 1 else r2(discount * x["total"] / subtotal) if subtotal else 0
            given = r2(given + share)
            net = r2(x["total"] - share)
            rate_g = x["it"]["gst_rate"]
            x["taxable"] = r2(net / (1 + rate_g / 100))
            x["gst"] = r2(net - x["taxable"])
        taxable = r2(sum(x["taxable"] for x in lines))
        gst = r2(sum(x["gst"] for x in lines))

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
             cust["gstin"] if cust else "", cust["address"] if cust else "", d.isoformat(), subtotal, discount, total,
             taxable, gst, paid, body.mode, body.note, now_iso()))
        bid = cur.lastrowid
        for x in lines:
            it = x["it"]
            wu = add_months(d, it["warranty_months"]).isoformat() if it["warranty_months"] else None
            con.execute(
                """INSERT INTO bill_lines(bill_id,item_id,name,spec,brand,unit,qty,rate,gst_rate,hsn,line_total,taxable,gst,
                                          serial,warranty_until) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (bid, it["id"], it["name"], it["spec"], it["brand"], it["unit"], x["qty"], x["rate"], it["gst_rate"],
                 it["hsn"], x["total"], x["taxable"], x["gst"], x["serial"], wu))
        for iid, q in need.items():
            con.execute("UPDATE items SET stock=? WHERE id=?", (r3(items[iid]["stock"] - q), iid))
            con.execute("INSERT INTO stock_moves(item_id,qty,reason,ref,created_at) VALUES (?,?,?,?,?)",
                        (iid, -r3(q), "SALE", bill_number(bid), now_iso()))
        if cust and paid > 0:
            con.execute("INSERT INTO payments(customer_id,bill_id,amount,mode,note,paid_on,created_at) VALUES (?,?,?,?,?,?,?)",
                        (cust["id"], bid, paid, body.mode, "At billing", d.isoformat(), now_iso()))
        return get_bill(con, bid)


@app.get("/api/bills", dependencies=OWN)
def bills_list(date_from: str = "", date_to: str = "", q: str = "", customer_id: int | None = None, limit: int = 200):
    sql = "SELECT * FROM bills WHERE 1=1"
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


@app.get("/api/bills/{bill_id}", dependencies=OWN)
def bill_get(bill_id: int):
    with db() as con:
        b = get_bill(con, bill_id)
        b["shop"] = get_settings(con)
        return b


@app.post("/api/bills/{bill_id}/cancel", dependencies=OWN)
def bill_cancel(bill_id: int, body: CancelIn):
    with db() as con:
        con.execute("BEGIN IMMEDIATE")
        b = get_bill(con, bill_id)
        if b["status"] != "ACTIVE":
            raise HTTPException(409, "This bill is already cancelled")
        for ln in b["lines"]:
            con.execute("UPDATE items SET stock=round(stock+?,3) WHERE id=?", (ln["qty"], ln["item_id"]))
            con.execute("INSERT INTO stock_moves(item_id,qty,reason,ref,note,created_at) VALUES (?,?,?,?,?,?)",
                        (ln["item_id"], ln["qty"], "CANCEL", b["number"], "Bill cancelled", now_iso()))
        con.execute("UPDATE bills SET status='CANCELLED', cancelled_at=?, cancel_reason=? WHERE id=?",
                    (now_iso(), clean_text(body.reason), bill_id))
        return get_bill(con, bill_id)


# --------------------------------------------------------------- warranty
@app.get("/api/warranty", dependencies=OWN)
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

        def collected(frm):
            a = one("SELECT COALESCE(SUM(amount),0) v FROM payments WHERE paid_on>=?", frm)["v"]
            w = one("SELECT COALESCE(SUM(paid),0) v FROM bills WHERE status='ACTIVE' AND customer_id IS NULL AND bill_date>=?", frm)["v"]
            return r2(a + w)

        dues = [customer_view(r) for r in con.execute(f"SELECT c.*, {balance_sql()} AS balance FROM customers c")]
        dues = sorted((d for d in dues if d["balance"] > 0.004), key=lambda d: -d["balance"])
        low = [item_view(r) for r in con.execute(
            "SELECT * FROM items WHERE active=1 AND low_stock>0 AND stock<=low_stock ORDER BY (stock/low_stock) LIMIT 50")]
        sv = one("SELECT COALESCE(SUM(stock*cost_price),0) v, COUNT(*) n FROM items WHERE active=1")
        return {
            "today": t.isoformat(),
            "sales_today": r2(s_today["t"]), "bills_today": s_today["n"], "collected_today": collected(t.isoformat()),
            "sales_month": r2(s_month["t"]), "bills_month": s_month["n"], "gst_month": r2(s_month["g"]),
            "collected_month": collected(month_start),
            "outstanding": r2(sum(d["balance"] for d in dues)), "owing_count": len(dues), "dues": dues[:10],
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
        low_stock=_parse_num(rec["low_stock"], "Low stock") if "low_stock" in rec else 0, opening_stock=stock)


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
                        "gst_rate": d.gst_rate, "hsn": d.hsn, "warranty_months": d.warranty_months, "low_stock": r3(d.low_stock)}
                table = "items"
            else:                    # the old balance is never overwritten by an upload
                cols = {"name": d.name, "kind": d.kind, "address": d.address, "gstin": d.gstin, "notes": d.notes}
                table = "customers"
            cols = {k: v for k, v in cols.items() if k in rec or (k == "kind" and "kind" in rec)}
            if cols:
                con.execute(f"UPDATE {table} SET " + ",".join(f"{k}=?" for k in cols) + " WHERE id=?", (*cols.values(), e["id"]))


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
                 "Warranty (months)", "Low stock alert", "Stock now"],
                ["FR PVC House Wire", "1.5 sq mm", "Polycab", "Wires & Cables", "m", 26, 22, 18, 8544, 0, 200, 1500],
                ["MCB Single Pole", "16A C-curve", "Legrand", "Switchgear", "pcs", 175, 140, 18, 8536, 12, 10, 40]]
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


# ------------------------------------------------------------------ pages
STATIC = BASE / "static"


@app.get("/", include_in_schema=False)
def page_owner():
    return FileResponse(STATIC / "owner.html", headers={"Cache-Control": "no-store"})


@app.get("/invoice/{bill_id}", include_in_schema=False)
def page_invoice(bill_id: int):
    return FileResponse(STATIC / "invoice.html", headers={"Cache-Control": "no-store"})


@app.get("/healthz", include_in_schema=False)
def healthz():
    return {"ok": True}
