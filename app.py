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
import hashlib
import hmac
import json
import os
import re
import secrets
import sqlite3
import time
from collections import defaultdict, deque
from contextlib import contextmanager
from datetime import date, datetime, timedelta, timezone
from pathlib import Path
from typing import Literal

from fastapi import Cookie, Depends, FastAPI, HTTPException, Request, Response
from fastapi.responses import FileResponse
from pydantic import BaseModel, Field, field_validator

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
                stock REAL NOT NULL DEFAULT 0, active INTEGER NOT NULL DEFAULT 1, created_at TEXT NOT NULL);
            CREATE UNIQUE INDEX IF NOT EXISTS idx_items_uniq ON items(lower(name), lower(spec), lower(brand));
            CREATE TABLE IF NOT EXISTS customers (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL, phone TEXT NOT NULL UNIQUE, kind TEXT NOT NULL DEFAULT 'retail',
                address TEXT NOT NULL DEFAULT '', gstin TEXT NOT NULL DEFAULT '', notes TEXT NOT NULL DEFAULT '',
                created_at TEXT NOT NULL);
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
    return (f"(COALESCE((SELECT SUM(total) FROM bills b WHERE b.customer_id={alias}.id AND b.status='ACTIVE'),0)"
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


def _insert_item(con, body: ItemIn) -> int:
    try:
        cur = con.execute(
            """INSERT INTO items(name,spec,brand,category,unit,sell_price,cost_price,gst_rate,hsn,warranty_months,
                                 low_stock,stock,active,created_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
            (body.name, body.spec, body.brand, body.category, body.unit, r2(body.sell_price), r2(body.cost_price),
             body.gst_rate, body.hsn, body.warranty_months, r3(body.low_stock), r3(body.opening_stock),
             1 if body.active else 0, now_iso()))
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
        iid = _insert_item(con, body)
        return item_view(con.execute("SELECT * FROM items WHERE id=?", (iid,)).fetchone())


@app.post("/api/items/load-sample", dependencies=OWN)
def items_sample():
    """Fill an empty shop with common electrical and automation items. Prices and GST are samples."""
    with db() as con:
        if con.execute("SELECT 1 FROM items LIMIT 1").fetchone():
            raise HTTPException(409, "The shop already has items - sample items are only for an empty shop")
        rows = json.loads((BASE / "seed_items.json").read_text(encoding="utf-8"))
        for s in rows:
            _insert_item(con, ItemIn(name=s["name"], spec=s["spec"], brand=s["brand"], category=s["category"],
                                     unit=s["unit"], sell_price=s["sell"], cost_price=s["cost"], gst_rate=s["gst"],
                                     hsn=s["hsn"], warranty_months=s["warranty"], low_stock=s["low"],
                                     opening_stock=s["stock"]))
        return {"added": len(rows)}


@app.patch("/api/items/{item_id}", dependencies=OWN)
def item_update(item_id: int, body: ItemIn):
    with db() as con:
        cur = con.execute("SELECT * FROM items WHERE id=?", (item_id,)).fetchone()
        if not cur:
            raise HTTPException(404, "Item not found")
        try:
            con.execute(
                """UPDATE items SET name=?,spec=?,brand=?,category=?,unit=?,sell_price=?,cost_price=?,gst_rate=?,hsn=?,
                          warranty_months=?,low_stock=?,active=? WHERE id=?""",
                (body.name, body.spec, body.brand, body.category, body.unit, r2(body.sell_price), r2(body.cost_price),
                 body.gst_rate, body.hsn, body.warranty_months, r3(body.low_stock), 1 if body.active else 0, item_id))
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
            cur = con.execute("INSERT INTO customers(name,phone,kind,address,gstin,notes,created_at) VALUES (?,?,?,?,?,?,?)",
                              (body.name, body.phone, body.kind, body.address, body.gstin, body.notes, now_iso()))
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
        entries.sort(key=lambda e: (e["at"], e["id"]), reverse=True)
        return {"customer": customer_view(r), "ledger": entries[:200]}


@app.patch("/api/customers/{cid}", dependencies=OWN)
def customer_update(cid: int, body: CustomerIn):
    with db() as con:
        if not con.execute("SELECT 1 FROM customers WHERE id=?", (cid,)).fetchone():
            raise HTTPException(404, "Customer not found")
        try:
            con.execute("UPDATE customers SET name=?,phone=?,kind=?,address=?,gstin=?,notes=? WHERE id=?",
                        (body.name, body.phone, body.kind, body.address, body.gstin, body.notes, cid))
        except sqlite3.IntegrityError:
            raise HTTPException(409, "Another customer already has this mobile number")
        r = con.execute(f"SELECT c.*, {balance_sql()} AS balance FROM customers c WHERE id=?", (cid,)).fetchone()
        return customer_view(r)


@app.delete("/api/customers/{cid}", dependencies=OWN)
def customer_delete(cid: int):
    with db() as con:
        if not con.execute("SELECT 1 FROM customers WHERE id=?", (cid,)).fetchone():
            raise HTTPException(404, "Customer not found")
        if (con.execute("SELECT 1 FROM bills WHERE customer_id=? LIMIT 1", (cid,)).fetchone()
                or con.execute("SELECT 1 FROM payments WHERE customer_id=? LIMIT 1", (cid,)).fetchone()):
            raise HTTPException(409, "This customer has bills or payments, so the record must be kept")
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
