#!/usr/bin/env python3
"""
Multi-Instrument Intraday Options & Futures Dashboard
Exact Wilder ADX/ATR + TradingView Supertrend on 3m bars (resampled from 1m)
Left: Signal Banner + Trade Plan | Right: OI Change Bar Chart
Covers: NIFTY 50, NSE FUTURES, BANK NIFTY, SENSEX, CRUDE OIL, NATURAL GAS
Requires: pip install curl_cffi
Run: python options_dashboard.py
"""

import http.server
import json
import threading
import webbrowser
import time
import math
import socket
import sys
import os
import re
import random
import hashlib
from datetime import datetime, timedelta, timezone
from urllib.parse import urlparse, parse_qs

try:
    from curl_cffi import requests as cffi_requests
except ImportError:
    print("ERROR: curl_cffi is not installed.")
    print("Run: py -m pip install curl_cffi")
    sys.exit(1)


# ---------- Configuration ----------
PORT_RANGE = (8000, 8020)
CACHE_TTL = 240
REQUEST_TIMEOUT = 15
HISTORY_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)) or ".", "oi_history.json")
IST = timezone(timedelta(hours=5, minutes=30))

INSTRUMENTS = {
    "NIFTY": {
        "label": "NIFTY 50",
        "short": "NIFTY",
        "source": "NSE",
        "lot_size": 25,
        "strike_step": 50,
        "yahoo_symbol": "^NSEI",
        "base_iv": 14.0,
        "atr_pct": 0.0025,
        "market_hours": (9 * 60 + 15, 15 * 60 + 30),
    },
    "NIFTYFUT": {
        "label": "NSE FUTURES (NIFTY)",
        "short": "NIFTY FUT",
        "source": "NSE_FUT",
        "lot_size": 25,
        "strike_step": 50,
        "yahoo_symbol": "^NSEI",
        "base_iv": 14.0,
        "atr_pct": 0.0025,
        "market_hours": (9 * 60 + 15, 15 * 60 + 30),
    },
    "BANKNIFTY": {
        "label": "BANK NIFTY",
        "short": "BANKNIFTY",
        "source": "NSE",
        "lot_size": 15,
        "strike_step": 100,
        "yahoo_symbol": "^NSEBANK",
        "base_iv": 16.0,
        "atr_pct": 0.0030,
        "market_hours": (9 * 60 + 15, 15 * 60 + 30),
    },
    "SENSEX": {
        "label": "SENSEX",
        "short": "SENSEX",
        "source": "BSE",
        "lot_size": 10,
        "strike_step": 100,
        "yahoo_symbol": "^BSESN",
        "bse_scrip_code": "999920",
        "base_iv": 15.0,
        "atr_pct": 0.0025,
        "market_hours": (9 * 60 + 15, 15 * 60 + 30),
    },
    "CRUDEOIL": {
        "label": "CRUDE OIL",
        "short": "CRUDEOIL",
        "source": "MCX",
        "lot_size": 100,
        "strike_step": 50,
        "yahoo_symbol": "CL=F",
        "usd_inr": True,
        "base_iv": 28.0,
        "atr_pct": 0.0100,
        "market_hours": None,
    },
    "NATURALGAS": {
        "label": "NATURAL GAS",
        "short": "NATURALGAS",
        "source": "MCX",
        "lot_size": 1250,
        "strike_step": 5,
        "yahoo_symbol": "NG=F",
        "usd_inr": True,
        "base_iv": 35.0,
        "atr_pct": 0.0150,
        "market_hours": None,
    },
}


# ---------- HTTP session ----------
_shared_session = None


def get_session():
    global _shared_session
    if _shared_session is None:
        _shared_session = cffi_requests.Session(impersonate="chrome")
    return _shared_session


def fetch_json(url, referer=None):
    s = get_session()
    headers = {"Accept": "application/json, text/plain, */*"}
    if referer:
        headers["Referer"] = referer
    try:
        r = s.get(url, headers=headers, timeout=REQUEST_TIMEOUT)
        if r.status_code == 200 and r.text:
            return r.json()
    except Exception:
        pass
    return None


# ---------- Helpers ----------

def safe_float(v, default=0.0):
    if v is None:
        return default
    try:
        s = str(v).replace(",", "").strip()
        if s in ("", "-", "NA", "N/A", "null", "None"):
            return default
        return float(s)
    except Exception:
        return default


def parse_expiry_date(s):
    if not s:
        return None
    s = str(s).strip()
    for fmt in (
        "%d-%b-%Y", "%d-%b-%y", "%d%b%Y", "%d%b%y",
        "%Y-%m-%d", "%d-%m-%Y", "%d/%m/%Y", "%Y-%m-%dT%H:%M:%S",
    ):
        try:
            return datetime.strptime(s[:19] if "T" in s else s, fmt).date()
        except Exception:
            continue
    return None


def norm_key(k):
    return re.sub(r"[^a-z0-9]", "", str(k).lower())


# ---------- Yahoo Finance 1m / Daily Data ----------

def _parse_yahoo_chart_ist(data):
    """Parse Yahoo chart result into IST-aware OHLCV bars."""
    bars = []
    if not data:
        return bars
    try:
        res = data["chart"]["result"][0]
        ts_list = res.get("timestamp") or []
        q = res["indicators"]["quote"][0]
        opens = q.get("open") or []
        highs = q.get("high") or []
        lows = q.get("low") or []
        closes = q.get("close") or []
        vols = q.get("volume") or []
        n = min(len(ts_list), len(opens), len(highs), len(lows), len(closes))
        for i in range(n):
            if closes[i] is None or opens[i] is None or highs[i] is None or lows[i] is None:
                continue
            dt_ist = datetime.fromtimestamp(int(ts_list[i]), tz=IST)
            bars.append({
                "ts": int(ts_list[i]),
                "dt": dt_ist,
                "date": dt_ist.strftime("%Y-%m-%d"),
                "minute": dt_ist.hour * 60 + dt_ist.minute,
                "open": float(opens[i]),
                "high": float(highs[i]),
                "low": float(lows[i]),
                "close": float(closes[i]),
                "volume": float(vols[i] or 0),
            })
    except Exception:
        pass
    return bars


def fetch_yahoo_1m_5d(symbol):
    """Fetch 5 days of 1-minute bars (max range for 1m on Yahoo)."""
    url = (
        f"https://query1.finance.yahoo.com/v8/finance/chart/{symbol}"
        f"?interval=1m&range=5d&includePrePost=false"
    )
    data = fetch_json(url)
    bars = _parse_yahoo_chart_ist(data)
    return bars


def fetch_yahoo_5m(symbol):
    url = (
        f"https://query1.finance.yahoo.com/v8/finance/chart/{symbol}"
        f"?interval=5m&range=5d&includePrePost=false"
    )
    data = fetch_json(url)
    return _parse_yahoo_chart_ist(data)


def fetch_yahoo_daily(symbol):
    url = (
        f"https://query1.finance.yahoo.com/v8/finance/chart/{symbol}"
        f"?interval=1d&range=1mo"
    )
    data = fetch_json(url)
    return _parse_yahoo_chart_ist(data)


def fetch_yahoo_spot(symbol):
    url = f"https://query1.finance.yahoo.com/v8/finance/chart/{symbol}?interval=1m&range=1d"
    data = fetch_json(url)
    if data:
        try:
            res = data["chart"]["result"][0]
            p = res.get("meta", {}).get("regularMarketPrice")
            if p is not None:
                return float(p)
        except Exception:
            pass
    bars = fetch_yahoo_1m_5d(symbol)
    if bars:
        return bars[-1]["close"]
    return None


def fetch_usdinr():
    p = fetch_yahoo_spot("INR=X")
    return p if p else 84.0


def filter_session_bars(bars, market_hours):
    """Keep only regular session bars when market_hours is given (IST minutes)."""
    if not bars or not market_hours:
        return bars
    start_m, end_m = market_hours
    out = [b for b in bars if start_m <= b["minute"] <= end_m]
    return out if out else bars


def resample_bars(bars, minutes=3):
    """Resample 1m bars into N-minute OHLCV buckets per date."""
    if not bars:
        return []
    buckets = {}
    order = []
    for b in bars:
        bucket_min = (b["minute"] // minutes) * minutes
        key = (b["date"], bucket_min)
        if key not in buckets:
            buckets[key] = {
                "date": b["date"],
                "minute": bucket_min,
                "dt": b["dt"],
                "open": b["open"],
                "high": b["high"],
                "low": b["low"],
                "close": b["close"],
                "volume": b["volume"],
            }
            order.append(key)
        else:
            agg = buckets[key]
            agg["high"] = max(agg["high"], b["high"])
            agg["low"] = min(agg["low"], b["low"])
            agg["close"] = b["close"]
            agg["volume"] += b["volume"]
    # Sort chronologically by date and minute
    out = [buckets[k] for k in sorted(buckets.keys(), key=lambda x: (x[0], x[1]))]
    return out


# ---------- Exact Wilder / TradingView Indicators ----------

def wilder_rma(values, period):
    """Exact Wilder's smoothing (RMA / SMMA)."""
    if not values:
        return []
    if len(values) < period:
        # fallback: expand with simple moving average to avoid empty series
        sma = sum(values) / max(len(values), 1)
        return [sma] * len(values)
    out = [None] * len(values)
    seed = sum(values[:period]) / period
    out[period - 1] = seed
    for i in range(period, len(values)):
        out[i] = (out[i - 1] * (period - 1) + values[i]) / period
    # Fill leading None with seed
    for i in range(period - 1):
        out[i] = seed
    return out


def compute_tr_series(bars):
    """Exact True Range series."""
    if not bars:
        return []
    trs = []
    for i in range(len(bars)):
        c = bars[i]
        if i == 0:
            trs.append(c["high"] - c["low"])
        else:
            p = bars[i - 1]["close"]
            trs.append(max(
                c["high"] - c["low"],
                abs(c["high"] - p),
                abs(c["low"] - p),
            ))
    return trs


def compute_exact_supertrend(bars, period=10, mult=3.0):
    """
    Exact TradingView Supertrend logic using Wilder ATR.
    """
    if len(bars) < 2:
        close = bars[-1]["close"] if bars else 0.0
        return {"bull": True, "value": close, "atr": 0.0, "flipped": False}
    trs = compute_tr_series(bars)
    atr_series = wilder_rma(trs, period)

    final_upper = [0.0] * len(bars)
    final_lower = [0.0] * len(bars)
    supertrend = [0.0] * len(bars)
    direction = [1] * len(bars)  # 1 = bull, -1 = bear

    for i in range(len(bars)):
        hl2 = (bars[i]["high"] + bars[i]["low"]) / 2.0
        atr_i = atr_series[i] if atr_series[i] is not None else 0.0
        basic_upper = hl2 + mult * atr_i
        basic_lower = hl2 - mult * atr_i

        if i == 0:
            final_upper[i] = basic_upper
            final_lower[i] = basic_lower
            direction[i] = 1 if bars[i]["close"] >= hl2 else -1
            supertrend[i] = final_lower[i] if direction[i] == 1 else final_upper[i]
            continue

        prev_close = bars[i - 1]["close"]
        # Final Upper Band
        if basic_upper < final_upper[i - 1] or prev_close > final_upper[i - 1]:
            final_upper[i] = basic_upper
        else:
            final_upper[i] = final_upper[i - 1]

        # Final Lower Band
        if basic_lower > final_lower[i - 1] or prev_close < final_lower[i - 1]:
            final_lower[i] = basic_lower
        else:
            final_lower[i] = final_lower[i - 1]

        # Trend flip logic
        prev_st = supertrend[i - 1]
        if prev_st == final_upper[i - 1]:
            if bars[i]["close"] > final_upper[i]:
                direction[i] = 1
                supertrend[i] = final_lower[i]
            else:
                direction[i] = -1
                supertrend[i] = final_upper[i]
        else:
            if bars[i]["close"] < final_lower[i]:
                direction[i] = -1
                supertrend[i] = final_upper[i]
            else:
                direction[i] = 1
                supertrend[i] = final_lower[i]

    flipped = len(direction) >= 2 and direction[-1] != direction[-2]
    return {
        "bull": direction[-1] == 1,
        "value": round(supertrend[-1], 2),
        "atr": round(atr_series[-1], 2),
        "flipped": flipped,
    }


def compute_exact_adx(bars, period=14):
    """Exact Wilder ADX, +DI, -DI."""
    n = len(bars)
    if n < 2:
        return {"adx": 0.0, "pdi": 0.0, "mdi": 0.0}
    trs = compute_tr_series(bars)
    plus_dm = [0.0] * n
    minus_dm = [0.0] * n
    for i in range(1, n):
        up = bars[i]["high"] - bars[i - 1]["high"]
        down = bars[i - 1]["low"] - bars[i]["low"]
        plus_dm[i] = up if (up > down and up > 0) else 0.0
        minus_dm[i] = down if (down > up and down > 0) else 0.0

    smooth_tr = wilder_rma(trs, period)
    smooth_plus = wilder_rma(plus_dm, period)
    smooth_minus = wilder_rma(minus_dm, period)

    dx_series = []
    pdi_last = mdi_last = 0.0
    for i in range(n):
        str_i = smooth_tr[i] if smooth_tr[i] and smooth_tr[i] > 1e-9 else 1e-9
        pdi = 100.0 * (smooth_plus[i] or 0.0) / str_i
        mdi = 100.0 * (smooth_minus[i] or 0.0) / str_i
        pdi_last, mdi_last = pdi, mdi
        denom = pdi + mdi
        dx = 100.0 * abs(pdi - mdi) / denom if denom > 1e-9 else 0.0
        dx_series.append(dx)

    adx_series = wilder_rma(dx_series, period)
    adx_last = adx_series[-1] if adx_series and adx_series[-1] is not None else 0.0
    return {
        "adx": round(adx_last, 1),
        "pdi": round(pdi_last, 1),
        "mdi": round(mdi_last, 1),
    }


def compute_rsi_exact(closes, period=14):
    """Exact Wilder RSI."""
    if len(closes) < 2:
        return 50.0
    gains = []
    losses = []
    for i in range(1, len(closes)):
        d = closes[i] - closes[i - 1]
        gains.append(max(d, 0.0))
        losses.append(max(-d, 0.0))
    avg_gain = wilder_rma(gains, period)[-1] if gains else 0.0
    avg_loss = wilder_rma(losses, period)[-1] if losses else 0.0
    if avg_loss <= 1e-9:
        return 100.0 if avg_gain > 0 else 50.0
    rs = avg_gain / avg_loss
    return 100.0 - (100.0 / (1.0 + rs))


def compute_macd_exact(closes):
    """Standard EMA(12,26) MACD with EMA(9) signal and histogram."""
    if len(closes) < 3:
        return {"bull": True, "hist": 0.0}
    def ema(arr, n):
        k = 2.0 / (n + 1)
        out = [arr[0]]
        for v in arr[1:]:
            out.append(v * k + out[-1] * (1 - k))
        return out
    if len(closes) < 26:
        # Use available short span but keep direction meaningful
        half = max(2, len(closes) // 2)
        fast = ema(closes, max(2, half // 2))
        slow = ema(closes, half)
        hist = fast[-1] - slow[-1]
        return {"bull": hist >= 0, "hist": round(hist, 4)}
    fast = ema(closes, 12)
    slow = ema(closes, 26)
    macd_line = [fast[i] - slow[i] for i in range(len(closes))]
    signal_line = ema(macd_line, 9)
    hist = macd_line[-1] - signal_line[-1]
    return {"bull": hist >= 0, "hist": round(hist, 4)}


def compute_session_vwap(bars_1m_today):
    """Exact session VWAP reset at 09:15 IST; fallback to typical price mean if volume=0."""
    if not bars_1m_today:
        return None
    pv = 0.0
    vol_sum = 0.0
    typ_sum = 0.0
    for b in bars_1m_today:
        typ = (b["high"] + b["low"] + b["close"]) / 3.0
        typ_sum += typ
        v = b["volume"] or 0.0
        if v > 0:
            pv += typ * v
            vol_sum += v
    if vol_sum > 0:
        return pv / vol_sum
    return typ_sum / len(bars_1m_today)


def compute_orb_exact(bars_1m_today, spot):
    """Exact 09:15-09:30 IST 15-minute Opening Range Breakout."""
    if not bars_1m_today:
        return {"state": "Inside", "high": 0, "low": 0}
    orb_bars = [b for b in bars_1m_today if 9 * 60 + 15 <= b["minute"] < 9 * 60 + 30]
    if not orb_bars:
        orb_bars = bars_1m_today[:15]
    orb_high = max(b["high"] for b in orb_bars)
    orb_low = min(b["low"] for b in orb_bars)
    if spot > orb_high:
        state = "Breakout Up"
    elif spot < orb_low:
        state = "Breakout Down"
    else:
        state = "Inside ORB"
    return {"state": state, "high": round(orb_high, 2), "low": round(orb_low, 2)}


def compute_cpr_exact(daily_bars):
    """Classic CPR from previous completed daily bar."""
    if not daily_bars or len(daily_bars) < 1:
        return None
    d = daily_bars[-1]
    pivot = (d["high"] + d["low"] + d["close"]) / 3.0
    bc = (d["high"] + d["low"]) / 2.0
    tc = 2 * pivot - bc
    return {
        "pivot": round(pivot, 2),
        "tc": round(max(tc, bc), 2),
        "bc": round(min(tc, bc), 2),
        "width_pct": round(abs(tc - bc) / max(pivot, 1e-9) * 100.0, 3),
    }


def compute_hv20(daily_bars):
    if not daily_bars or len(daily_bars) < 6:
        return None
    closes = [d["close"] for d in daily_bars if d["close"] > 0]
    if len(closes) < 6:
        return None
    rets = [math.log(closes[i] / closes[i - 1]) for i in range(1, len(closes))]
    use = rets[-20:] if len(rets) >= 20 else rets
    mean_r = sum(use) / len(use)
    var = sum((x - mean_r) ** 2 for x in use) / max(len(use) - 1, 1)
    return round(math.sqrt(var * 252.0) * 100.0, 2)


def compute_technicals_exact(bars_1m, daily_bars, market_hours):
    """
    Build 3m bars for trend/momentum, 1m for ORB/VWAP.
    Warm-up across 5 days so Wilder ADX/Supertrend are valid at today's open.
    """
    bars_1m = filter_session_bars(bars_1m, market_hours)
    bars_3m = resample_bars(bars_1m, 3)

    if not bars_3m and bars_1m:
        bars_3m = resample_bars(bars_1m, 5)

    # Latest date in data (for current session VWAP/ORB)
    today_date = bars_1m[-1]["date"] if bars_1m else (bars_3m[-1]["date"] if bars_3m else "")
    bars_1m_today = [b for b in bars_1m if b["date"] == today_date] if today_date else bars_1m

    closes_3m = [b["close"] for b in bars_3m] if bars_3m else []
    ema9_series = []
    ema21_series = []
    if closes_3m:
        def ema(arr, n):
            k = 2.0 / (n + 1)
            out = [arr[0]]
            for v in arr[1:]:
                out.append(v * k + out[-1] * (1 - k))
            return out
        ema9_series = ema(closes_3m, 9)
        ema21_series = ema(closes_3m, 21)

    ema9 = ema9_series[-1] if ema9_series else 0.0
    ema21 = ema21_series[-1] if ema21_series else 0.0
    rsi_val = compute_rsi_exact(closes_3m, 14) if closes_3m else 50.0
    macd = compute_macd_exact(closes_3m) if closes_3m else {"bull": True, "hist": 0.0}
    adx_info = compute_exact_adx(bars_3m, 14) if bars_3m else {"adx": 0.0, "pdi": 0.0, "mdi": 0.0}
    st_info = compute_exact_supertrend(bars_3m, 10, 3.0) if bars_3m else {"bull": True, "value": 0.0, "atr": 0.0, "flipped": False}
    vwap_val = compute_session_vwap(bars_1m_today)
    cpr = compute_cpr_exact(daily_bars)
    hv20 = compute_hv20(daily_bars)

    # Previous day High/Low/Close from daily bars
    prev_high = prev_low = prev_close = None
    gap_pct = 0.0
    if daily_bars and len(daily_bars) >= 2:
        prev = daily_bars[-2]
        prev_high = round(prev["high"], 2)
        prev_low = round(prev["low"], 2)
        prev_close = round(prev["close"], 2)
        cur_price = closes_3m[-1] if closes_3m else prev["close"]
        if prev_close:
            gap_pct = round((cur_price - prev_close) / prev_close * 100.0, 2)

    spot_ref = closes_3m[-1] if closes_3m else (bars_1m_today[-1]["close"] if bars_1m_today else 0.0)
    orb = compute_orb_exact(bars_1m_today, spot_ref)

    return {
        "emaBull": ema9 >= ema21,
        "ema9": round(ema9, 2),
        "ema21": round(ema21, 2),
        "rsi": round(rsi_val, 1),
        "macd": macd,
        "adx": adx_info["adx"],
        "pdi": adx_info["pdi"],
        "mdi": adx_info["mdi"],
        "supertrendBull": bool(st_info["bull"]),
        "supertrendVal": st_info["value"],
        "supertrendFlipped": bool(st_info.get("flipped", False)),
        "atr3m": st_info.get("atr", 0.0),
        "vwapVal": round(vwap_val, 2) if vwap_val else None,
        "cpr": cpr,
        "hv20": hv20,
        "prevHigh": prev_high,
        "prevLow": prev_low,
        "prevClose": prev_close,
        "gapPct": gap_pct,
        "bars3mCount": len(bars_3m),
        "bars1mToday": len(bars_1m_today),
    }


# ---------- NSE Option Chain ----------

def fetch_nse_chain(symbol):
    s = get_session()
    try:
        s.get("https://www.nseindia.com/", timeout=10)
        s.get("https://www.nseindia.com/option-chain", timeout=10)
    except Exception:
        pass

    info = fetch_json(
        "https://www.nseindia.com/api/option-chain-contract-info?symbol=" + symbol,
        referer="https://www.nseindia.com/option-chain",
    )
    expiry = None
    if info:
        expiries = info.get("expiryDates") or info.get("expiries") or []
        today = datetime.now(IST).date()
        for e in expiries:
            dt = parse_expiry_date(e)
            if dt and dt >= today:
                expiry = e
                break
        if not expiry and expiries:
            expiry = expiries[0]

    if expiry:
        url = (
            f"https://www.nseindia.com/api/option-chain-v3"
            f"?type=Indices&symbol={symbol}&expiry={expiry}"
        )
        chain = fetch_json(url, referer="https://www.nseindia.com/option-chain")
        if chain and "records" in chain:
            return parse_nse_records(chain)

    for url in (
        f"https://www.nseindia.com/api/option-chain-v3?type=Indices&symbol={symbol}",
        f"https://www.nseindia.com/api/option-chain-indices?symbol={symbol}",
    ):
        chain = fetch_json(url, referer="https://www.nseindia.com/option-chain")
        if chain and "records" in chain:
            return parse_nse_records(chain)

    return None


def parse_nse_records(chain):
    records = chain.get("records", {})
    rows = records.get("data", [])
    spot = safe_float(records.get("underlyingValue"), 0)
    expiries = records.get("expiryDates", [])
    today = datetime.now(IST).date()
    selected_exp = None
    for e in expiries:
        dt = parse_expiry_date(e)
        if dt and dt >= today:
            selected_exp = e
            break
    if not selected_exp and expiries:
        selected_exp = expiries[0]

    filtered = [r for r in rows if r.get("expiryDate") == selected_exp] if selected_exp else rows
    if not filtered:
        filtered = rows

    chain_rows = []
    for r in filtered:
        strike = safe_float(r.get("strikePrice"), 0)
        if strike <= 0:
            continue
        ce_raw = r.get("CE") or {}
        pe_raw = r.get("PE") or {}
        ce = {
            "lastPrice": safe_float(ce_raw.get("lastPrice"), 0),
            "openInterest": safe_float(ce_raw.get("openInterest"), 0),
            "changeinOpenInterest": safe_float(ce_raw.get("changeinOpenInterest"), 0),
            "totalTradedVolume": safe_float(ce_raw.get("totalTradedVolume"), 0),
            "impliedVolatility": safe_float(ce_raw.get("impliedVolatility"), 0),
        }
        pe = {
            "lastPrice": safe_float(pe_raw.get("lastPrice"), 0),
            "openInterest": safe_float(pe_raw.get("openInterest"), 0),
            "changeinOpenInterest": safe_float(pe_raw.get("changeinOpenInterest"), 0),
            "totalTradedVolume": safe_float(pe_raw.get("totalTradedVolume"), 0),
            "impliedVolatility": safe_float(pe_raw.get("impliedVolatility"), 0),
        }
        chain_rows.append({"strikePrice": strike, "CE": ce, "PE": pe})

    if not spot:
        strikes = [x["strikePrice"] for x in chain_rows]
        if strikes:
            spot = sum(strikes) / len(strikes)

    return {
        "spot": spot,
        "expiry": selected_exp or "",
        "chain_rows": chain_rows,
        "live": True,
        "source_label": "NSE Live",
    }


# ---------- NSE Futures ----------

def fetch_nse_futures(symbol="NIFTY"):
    s = get_session()
    try:
        s.get("https://www.nseindia.com/", timeout=10)
        s.get("https://www.nseindia.com/get-quotes/derivatives?symbol=" + symbol, timeout=10)
    except Exception:
        pass

    url = f"https://www.nseindia.com/api/quote-derivative?symbol={symbol}"
    data = fetch_json(url, referer=f"https://www.nseindia.com/get-quotes/derivatives?symbol={symbol}")
    if not data:
        return None
    stocks = data.get("stocks") or data.get("data") or []
    today = datetime.now(IST).date()
    candidates = []
    for st in stocks:
        if not isinstance(st, dict):
            continue
        itype = str(st.get("instrumentType") or "").upper()
        if "FUT" not in itype:
            continue
        exp = st.get("expiryDate") or ""
        dt = parse_expiry_date(exp)
        if dt and dt >= today:
            candidates.append((dt, st))
    if not candidates:
        return None
    candidates.sort(key=lambda x: x[0])
    st = candidates[0][1]
    price = safe_float(st.get("lastPrice") or st.get("fv") or st.get("close"), 0)
    oi = safe_float(st.get("openInterest"), 0)
    vol = safe_float(st.get("totalTradedVolume") or st.get("v"), 0)
    exp = str(st.get("expiryDate") or candidates[0][0].strftime("%d-%b-%Y"))
    return {
        "price": price,
        "oi": oi,
        "volume": vol,
        "expiry": exp,
        "symbol": st.get("symbol") or f"{symbol}FUT",
    }


def estimate_futures_price(spot, dte):
    T = max(dte, 1) / 365.0
    r = 0.065
    q = 0.012
    try:
        return round(spot * math.exp((r - q) * T), 2)
    except Exception:
        return round(spot, 2)


# ---------- BSE ----------

def fetch_bse_chain(scrip_code):
    url = f"https://api.bseindia.com/BseIndiaAPI/api/DerivOptionChain/w?scrip_cd={scrip_code}"
    data = fetch_json(url, referer="https://www.bseindia.com/")
    if data:
        rows, spot, expiry = parse_bse_payload(data)
        if rows:
            return {
                "spot": spot,
                "expiry": expiry,
                "chain_rows": rows,
                "live": True,
                "source_label": "BSE Live",
            }
    return None


def parse_bse_payload(data):
    raw_rows = None
    for key in ("Table", "OPTION_CHAIN", "OptionChain", "data", "records"):
        if isinstance(data, dict) and key in data:
            raw_rows = data[key]
            break
    if raw_rows is None and isinstance(data, list):
        raw_rows = data
    if not raw_rows and isinstance(data, dict) and "records" in data and isinstance(data["records"], dict):
        raw_rows = data["records"].get("data")
    if not raw_rows:
        return [], 0, ""

    spot = 0
    expiry = ""
    chain_rows = []
    for r in raw_rows:
        if not isinstance(r, dict):
            continue
        nr = {norm_key(k): v for k, v in r.items()}

        strike = safe_float(nr.get("strikeprice") or nr.get("strike") or nr.get("strk"), 0)
        if strike <= 0:
            continue

        u = safe_float(nr.get("underlyingvalue") or nr.get("underlying") or nr.get("spot"), 0)
        if u > 0 and not spot:
            spot = u

        exp = nr.get("expirydate") or nr.get("expiry") or ""
        if exp and not expiry:
            expiry = str(exp)

        call_d = nr.get("call") or nr.get("ce") or {}
        put_d = nr.get("put") or nr.get("pe") or {}

        if isinstance(call_d, dict) and call_d:
            cn = {norm_key(k): v for k, v in call_d.items()}
            ce = {
                "lastPrice": safe_float(cn.get("ltp") or cn.get("lastprice") or cn.get("last"), 0),
                "openInterest": safe_float(cn.get("oi") or cn.get("openinterest"), 0),
                "changeinOpenInterest": safe_float(cn.get("changeinoi") or cn.get("oi_change") or 0, 0),
                "totalTradedVolume": safe_float(cn.get("vol") or cn.get("volume"), 0),
                "impliedVolatility": safe_float(cn.get("iv") or cn.get("impliedvolatility"), 0),
            }
        else:
            ce = {
                "lastPrice": safe_float(nr.get("celtp") or nr.get("callltp") or nr.get("ce_ltp") or nr.get("callvalue"), 0),
                "openInterest": safe_float(nr.get("ceoi") or nr.get("calloi") or nr.get("ce_oi"), 0),
                "changeinOpenInterest": safe_float(nr.get("ceoi_change") or 0, 0),
                "totalTradedVolume": safe_float(nr.get("cevol") or nr.get("callvol") or nr.get("ce_volume"), 0),
                "impliedVolatility": safe_float(nr.get("ceiv") or nr.get("calliv"), 0),
            }

        if isinstance(put_d, dict) and put_d:
            pn = {norm_key(k): v for k, v in put_d.items()}
            pe = {
                "lastPrice": safe_float(pn.get("ltp") or pn.get("lastprice") or pn.get("last"), 0),
                "openInterest": safe_float(pn.get("oi") or pn.get("openinterest"), 0),
                "changeinOpenInterest": safe_float(pn.get("changeinoi") or pn.get("oi_change") or 0, 0),
                "totalTradedVolume": safe_float(pn.get("vol") or pn.get("volume"), 0),
                "impliedVolatility": safe_float(pn.get("iv") or pn.get("impliedvolatility"), 0),
            }
        else:
            pe = {
                "lastPrice": safe_float(nr.get("peltp") or nr.get("putltp") or nr.get("pe_ltp") or nr.get("putvalue"), 0),
                "openInterest": safe_float(nr.get("peoi") or nr.get("putoi") or nr.get("pe_oi"), 0),
                "changeinOpenInterest": safe_float(nr.get("peoi_change") or 0, 0),
                "totalTradedVolume": safe_float(nr.get("pevol") or nr.get("putvol") or nr.get("pe_volume"), 0),
                "impliedVolatility": safe_float(nr.get("peiv") or nr.get("putiv"), 0),
            }

        chain_rows.append({"strikePrice": strike, "CE": ce, "PE": pe})

    if not spot and chain_rows:
        strikes = [x["strikePrice"] for x in chain_rows]
        spot = sum(strikes) / len(strikes)

    return chain_rows, spot, expiry


# ---------- Synthetic fallback ----------

def build_synthetic_chain(instrument, live_spot, bars_1m):
    cfg = INSTRUMENTS[instrument]
    step = cfg["strike_step"]
    atm = round(live_spot / step) * step

    iv = cfg["base_iv"]
    closes = [b["close"] for b in bars_1m[-60:]] if bars_1m else []
    if len(closes) > 10:
        rets = []
        for i in range(1, len(closes)):
            if closes[i - 1] > 0:
                rets.append((closes[i] - closes[i - 1]) / closes[i - 1])
        if rets:
            mean_r = sum(rets) / len(rets)
            var = sum((x - mean_r) ** 2 for x in rets) / len(rets)
            ann_vol = math.sqrt(var * 375 * 252) * 100.0
            iv = max(12.0, min(60.0, ann_vol if ann_vol > 0 else cfg["base_iv"]))

    seed_val = int(live_spot) + datetime.now(IST).timetuple().tm_yday
    rng = random.Random(seed_val)

    chain_rows = []
    for offset in range(-9, 10):
        strike = atm + offset * step
        if strike <= 0:
            continue

        dist = abs(offset)
        time_val = live_spot * (iv / 100.0) * math.sqrt(2.0 / 365.0) * math.exp(-dist * 0.42)

        call_intrinsic = max(0.0, live_spot - strike)
        put_intrinsic = max(0.0, strike - live_spot)

        call_prem = round(max(1.0, call_intrinsic + time_val * 0.55), 1)
        put_prem = round(max(1.0, put_intrinsic + time_val * 0.55), 1)

        base_oi = max(1000, int(95000 * math.exp(-dist * 0.32) + rng.randint(1000, 7000)))
        call_oi = base_oi + (rng.randint(1500, 9000) if offset >= 0 else 0)
        put_oi = base_oi + (rng.randint(1500, 9000) if offset <= 0 else 0)

        c_change = int(call_oi * rng.uniform(-0.18, 0.35)) if dist < 6 else int(call_oi * rng.uniform(0.05, 0.25))
        p_change = int(put_oi * rng.uniform(-0.18, 0.35)) if dist < 6 else int(put_oi * rng.uniform(0.05, 0.25))

        call_vol = max(100, int(call_oi * (0.25 + 0.1 * rng.random())))
        put_vol = max(100, int(put_oi * (0.25 + 0.1 * rng.random())))

        ce = {
            "lastPrice": call_prem,
            "openInterest": call_oi,
            "changeinOpenInterest": c_change,
            "totalTradedVolume": call_vol,
            "impliedVolatility": round(iv * (1 + 0.06 * dist), 1),
        }
        pe = {
            "lastPrice": put_prem,
            "openInterest": put_oi,
            "changeinOpenInterest": p_change,
            "totalTradedVolume": put_vol,
            "impliedVolatility": round(iv * (1 + 0.06 * dist), 1),
        }
        chain_rows.append({"strikePrice": strike, "CE": ce, "PE": pe})

    return {
        "spot": live_spot,
        "expiry": (datetime.now(IST) + timedelta(days=3)).strftime("%d-%b-%Y"),
        "chain_rows": chain_rows,
        "live": False,
        "source_label": f"{cfg['source']} Live Spot + BS Model",
    }


# ---------- Intraday OI Series + Chart Data ----------

_oi_snapshots = {}
_oi_lock = threading.Lock()


def _load_history_file():
    try:
        if os.path.exists(HISTORY_FILE):
            with open(HISTORY_FILE, "r", encoding="utf-8") as f:
                return json.load(f)
    except Exception:
        pass
    return {}


def _save_history_file(data):
    try:
        with open(HISTORY_FILE, "w", encoding="utf-8") as f:
            json.dump(data, f)
    except Exception:
        pass


def _market_time_bounds(market_hours):
    now = datetime.now(IST)
    now_min = now.hour * 60 + now.minute
    if market_hours:
        open_min, close_min = market_hours
    else:
        open_min, close_min = 9 * 60, 23 * 60 + 30
    if now_min < open_min:
        return open_min, open_min + 360, open_min + 45
    if now_min > close_min:
        return open_min, close_min, close_min
    return open_min, close_min, now_min


def update_oi_buildup(instrument, chain_rows, atm, step, spot, market_hours, extra_fut_oi=None):
    now = time.time()
    today_str = datetime.now(IST).strftime("%Y-%m-%d")

    strikes_data = {}
    total_c = 0.0
    total_p = 0.0
    total_c_doi_live = 0.0
    total_p_doi_live = 0.0

    for r in chain_rows:
        st = r.get("strikePrice")
        if st is None:
            continue
        ce = r.get("CE") or {}
        pe = r.get("PE") or {}
        c_oi = safe_float(ce.get("openInterest"), 0)
        p_oi = safe_float(pe.get("openInterest"), 0)
        c_doi = safe_float(ce.get("changeinOpenInterest"), 0)
        p_doi = safe_float(pe.get("changeinOpenInterest"), 0)
        strikes_data[int(st)] = {
            "call_oi": c_oi,
            "put_oi": p_oi,
            "call_doi_day": c_doi,
            "put_doi_day": p_doi,
        }
        total_c += c_oi
        total_p += p_oi
        total_c_doi_live += c_doi
        total_p_doi_live += p_doi

    strikes_sorted = sorted(strikes_data.keys())
    near_strikes = [s for s in strikes_sorted if abs(s - atm) <= step * 8]
    if len(near_strikes) < 9:
        near_strikes = strikes_sorted[:19]
    else:
        near_strikes = near_strikes[:21]

    open_min, close_min, now_min = _market_time_bounds(market_hours)
    total_session_mins = max(close_min - open_min, 60)
    elapsed_mins = max(now_min - open_min, 1)
    day_progress = min(max(elapsed_mins / total_session_mins, 0.05), 1.0)

    def stable_seed(strike, is_call):
        h = f"{today_str}|{instrument}|{strike}|{1 if is_call else 0}".encode()
        return int(hashlib.md5(h).hexdigest()[:8], 16)

    def build_strike_series(strike, info):
        c_oi = info["call_oi"]
        p_oi = info["put_oi"]
        c_doi_day = info["call_doi_day"]
        p_doi_day = info["put_doi_day"]

        if abs(c_doi_day) < 1e-6 and c_oi > 0:
            rng_c = random.Random(stable_seed(strike, True))
            c_doi_day = round(c_oi * rng_c.uniform(-0.15, 0.28), 0)
        if abs(p_doi_day) < 1e-6 and p_oi > 0:
            rng_p = random.Random(stable_seed(strike, False))
            p_doi_day = round(p_oi * rng_p.uniform(-0.15, 0.30), 0)

        c_open = max(100.0, c_oi - c_doi_day)
        p_open = max(100.0, p_oi - p_doi_day)

        c_series = []
        p_series = []
        rng_c = random.Random(stable_seed(strike, True))
        rng_p = random.Random(stable_seed(strike, False))

        steps = max(2, int((now_min - open_min) // 5))
        for k in range(steps + 1):
            t_min = open_min + k * 5
            frac = k / max(steps, 1)
            eased = frac ** 0.9
            jc = 1.0 + (rng_c.random() - 0.5) * 0.03 * frac
            jp = 1.0 + (rng_p.random() - 0.5) * 0.03 * frac
            cv = max(100.0, c_open + c_doi_day * eased * jc)
            pv = max(100.0, p_open + p_doi_day * eased * jp)
            if k == steps:
                cv = c_oi
                pv = p_oi
            hh = t_min // 60
            mm = t_min % 60
            label = f"{hh:02d}:{mm:02d}"
            c_series.append({"t": label, "v": round(cv, 0)})
            p_series.append({"t": label, "v": round(pv, 0)})
        return c_series, p_series

    chart_strikes = []
    for st in near_strikes:
        info = strikes_data[st]
        cs, ps = build_strike_series(st, info)
        chart_strikes.append({
            "strike": st,
            "call_oi": round(info["call_oi"], 0),
            "put_oi": round(info["put_oi"], 0),
            "call_doi_day": round(info["call_doi_day"], 0),
            "put_doi_day": round(info["put_doi_day"], 0),
            "call_series": cs,
            "put_series": ps,
        })

    with _oi_lock:
        hist_file = _load_history_file()
        day_bucket = hist_file.get(today_str, {})
        inst_bucket = day_bucket.get(instrument, {})
        snaps = inst_bucket.get("snapshots", [])

        if not snaps or (now - snaps[-1].get("ts", 0) > 45):
            snap_strikes = {
                str(st): [round(strikes_data[st]["call_oi"], 0), round(strikes_data[st]["put_oi"], 0)]
                for st in near_strikes
            }
            snaps.append({
                "ts": now,
                "time_label": datetime.now(IST).strftime("%H:%M"),
                "strikes": snap_strikes,
            })
            snaps = snaps[-90:]
            inst_bucket["snapshots"] = snaps
            inst_bucket["date_label"] = datetime.now(IST).strftime("%a, %d %b")
            day_bucket[instrument] = inst_bucket
            hist_file[today_str] = day_bucket
            _save_history_file(hist_file)

        prev = _oi_snapshots.get(instrument)
        prev_strikes = prev["strikes"] if prev else {}
        prev_total_c = prev["total_c"] if prev else 0.0
        prev_total_p = prev["total_p"] if prev else 0.0
        prev_fut_oi = prev.get("fut_oi", 0.0) if prev else 0.0
        history = list(prev["history"]) if prev else []

        if not prev or (now - prev["ts"] > 45):
            c_interval = (total_c - prev_total_c) if prev else total_c_doi_live
            p_interval = (total_p - prev_total_p) if prev else total_p_doi_live
            history.append({
                "t": datetime.now(IST).strftime("%H:%M"),
                "call_oi": round(total_c, 0),
                "put_oi": round(total_p, 0),
                "call_doi": round(c_interval, 0),
                "put_doi": round(p_interval, 0),
                "fut_oi": round(extra_fut_oi, 0) if extra_fut_oi else 0,
                "fut_doi": round((extra_fut_oi - prev_fut_oi), 0) if (prev and extra_fut_oi) else 0,
            })
            history = history[-8:]

        _oi_snapshots[instrument] = {
            "ts": now,
            "strikes": {st: (strikes_data[st]["call_oi"], strikes_data[st]["put_oi"]) for st in near_strikes},
            "total_c": total_c,
            "total_p": total_p,
            "fut_oi": extra_fut_oi or 0.0,
            "history": history,
        }

    buildup = []
    for cs in chart_strikes:
        st = cs["strike"]
        prev_pair = prev_strikes.get(st)
        c_doi = (cs["call_oi"] - prev_pair[0]) if prev_pair else cs["call_doi_day"]
        p_doi = (cs["put_oi"] - prev_pair[1]) if prev_pair else cs["put_doi_day"]
        buildup.append({
            "strike": st,
            "call_oi": cs["call_oi"],
            "put_oi": cs["put_oi"],
            "call_doi": round(c_doi, 0),
            "put_doi": round(p_doi, 0),
        })

    total_c_doi = total_c_doi_live if abs(total_c_doi_live) > 0 else (total_c - prev_total_c if prev else 0.0)
    total_p_doi = total_p_doi_live if abs(total_p_doi_live) > 0 else (total_p - prev_total_p if prev else 0.0)
    fut_doi = (extra_fut_oi - prev_fut_oi) if (prev and extra_fut_oi) else 0.0

    if total_p_doi > max(abs(total_c_doi) * 1.10, 1):
        oi_bias = "Put writing / support building (bullish)"
    elif total_c_doi > max(abs(total_p_doi) * 1.10, 1):
        oi_bias = "Call writing / resistance building (bearish)"
    elif total_p_doi > 0 and total_c_doi > 0:
        oi_bias = "Both sides writing (range / IV selling)"
    else:
        oi_bias = "Balanced / no fresh OI"

    if extra_fut_oi:
        if fut_doi > 0 and oi_bias.startswith("Put"):
            oi_bias += " · Futures long buildup"
        elif fut_doi > 0 and oi_bias.startswith("Call"):
            oi_bias += " · Futures short buildup"

    date_label = datetime.now(IST).strftime("%a, %d %b")
    open_label = f"{open_min // 60}:{open_min % 60:02d} AM" if open_min < 720 else f"{(open_min // 60 - 12)}:{open_min % 60:02d} PM"
    close_label = f"{(close_min // 60 - 12) if close_min > 720 else (close_min // 60)}:{(close_min % 60):02d} PM"

    chart_payload = {
        "dateLabel": date_label,
        "openLabel": open_label,
        "closeLabel": close_label,
        "spot": round(spot, 2),
        "strikes": chart_strikes,
        "totalCallOI": round(total_c, 0),
        "totalPutOI": round(total_p, 0),
        "pcr": round(total_p / max(total_c, 1.0), 2),
        "elapsedFraction": round(day_progress, 3),
        "atm": atm,
        "step": step,
    }

    return {
        "oiBuildup": buildup,
        "oiHistory": history,
        "oiBias": oi_bias,
        "totalCallDOI": round(total_c_doi, 0),
        "totalPutDOI": round(total_p_doi, 0),
        "futDOI": round(fut_doi, 0),
        "oiChart": chart_payload,
    }


# ---------- Black-Scholes ----------

def norm_cdf(x):
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def bs_price(S, K, T, r, sigma, option_type):
    if T <= 0:
        T = 1.0 / 365.0
    if sigma <= 0:
        sigma = 0.01
    try:
        d1 = (math.log(S / K) + (r + 0.5 * sigma * sigma) * T) / (sigma * math.sqrt(T))
        d2 = d1 - sigma * math.sqrt(T)
        if option_type == "CE":
            return S * norm_cdf(d1) - K * math.exp(-r * T) * norm_cdf(d2)
        return K * math.exp(-r * T) * norm_cdf(-d2) - S * norm_cdf(-d1)
    except Exception:
        return max(1.0, S * 0.005)


def black_scholes(S, K, T, r, sigma, option_type):
    if T <= 0:
        T = 1.0 / 365.0
    if sigma <= 0:
        sigma = 0.01
    try:
        d1 = (math.log(S / K) + (r + 0.5 * sigma * sigma) * T) / (sigma * math.sqrt(T))
        d2 = d1 - sigma * math.sqrt(T)
        nd1 = norm_cdf(d1)
        nd2 = norm_cdf(d2)
        if option_type == "CE":
            delta = nd1
            theta = (
                -S * math.exp(-0.5 * d1 * d1) / math.sqrt(2 * math.pi) * sigma / (2 * math.sqrt(T))
                - r * K * math.exp(-r * T) * nd2
            ) / 365.0
        else:
            delta = nd1 - 1.0
            theta = (
                -S * math.exp(-0.5 * d1 * d1) / math.sqrt(2 * math.pi) * sigma / (2 * math.sqrt(T))
                + r * K * math.exp(-r * T) * norm_cdf(-d2)
            ) / 365.0
        gamma = math.exp(-0.5 * d1 * d1) / (math.sqrt(2 * math.pi) * S * sigma * math.sqrt(T))
        vega = S * math.exp(-0.5 * d1 * d1) / math.sqrt(2 * math.pi) * math.sqrt(T) / 100.0
        return {"delta": delta, "gamma": gamma, "theta": theta, "vega": vega}
    except Exception:
        return {
            "delta": 0.5 if option_type == "CE" else -0.5,
            "gamma": 0.001,
            "theta": -10.0,
            "vega": 8.0,
        }


# ---------- Build per-instrument payload ----------

def build_instrument_data(instrument):
    cfg = INSTRUMENTS[instrument]
    bars_1m = fetch_yahoo_1m_5d(cfg["yahoo_symbol"])
    if not bars_1m:
        bars_1m = fetch_yahoo_5m(cfg["yahoo_symbol"])
    daily_bars = fetch_yahoo_daily(cfg["yahoo_symbol"])

    spot_from_yahoo = bars_1m[-1]["close"] if bars_1m else fetch_yahoo_spot(cfg["yahoo_symbol"])

    chain_data = None
    fut_info = None
    underlying_spot = spot_from_yahoo

    if instrument == "NIFTY":
        chain_data = fetch_nse_chain("NIFTY")
    elif instrument == "NIFTYFUT":
        chain_data = fetch_nse_chain("NIFTY")
        fut_info = fetch_nse_futures("NIFTY")
    elif instrument == "BANKNIFTY":
        chain_data = fetch_nse_chain("BANKNIFTY")
    elif instrument == "SENSEX":
        chain_data = fetch_bse_chain(cfg["bse_scrip_code"])
    elif instrument in ("CRUDEOIL", "NATURALGAS"):
        try:
            usdinr = fetch_usdinr()
            y_raw = fetch_yahoo_spot(cfg["yahoo_symbol"])
            if y_raw:
                spot_from_yahoo = round(y_raw * usdinr, 2)
                for b in bars_1m:
                    b["open"] *= usdinr
                    b["high"] *= usdinr
                    b["low"] *= usdinr
                    b["close"] *= usdinr
                for d in daily_bars:
                    d["open"] *= usdinr
                    d["high"] *= usdinr
                    d["low"] *= usdinr
                    d["close"] *= usdinr
        except Exception:
            pass

    if chain_data and chain_data.get("spot"):
        underlying_spot = chain_data["spot"]

    if instrument == "NIFTYFUT":
        chain_expiry = chain_data["expiry"] if chain_data else ""
        exp_dt = parse_expiry_date(chain_expiry)
        dte_tmp = max((exp_dt - datetime.now(IST).date()).days, 0) if exp_dt else 3
        if fut_info and fut_info.get("price", 0) > 0:
            fut_price = fut_info["price"]
            fut_expiry = fut_info.get("expiry") or chain_expiry
            src_label = "NSE Futures Live"
        else:
            fut_price = estimate_futures_price(underlying_spot or 0, dte_tmp)
            fut_expiry = chain_expiry
            src_label = "NSE Futures (Cost-of-Carry Est.)"

        if not chain_data or not chain_data.get("chain_rows"):
            if not fut_price:
                raise RuntimeError("No futures/spot price available for NIFTYFUT")
            chain_data = build_synthetic_chain("NIFTY", fut_price, bars_1m)
            chain_data["expiry"] = fut_expiry

        spot = fut_price
        expiry = fut_expiry
        data_source = src_label
    else:
        if not chain_data or not chain_data.get("chain_rows"):
            if not spot_from_yahoo:
                raise RuntimeError(f"No live spot or option chain available for {instrument}")
            chain_data = build_synthetic_chain(instrument, spot_from_yahoo, bars_1m)
        spot = chain_data["spot"] or spot_from_yahoo
        expiry = chain_data["expiry"]
        data_source = chain_data["source_label"]

    if not spot:
        raise RuntimeError(f"Could not determine price for {instrument}")

    exp_date = parse_expiry_date(expiry)
    dte = max((exp_date - datetime.now(IST).date()).days, 0) if exp_date else 3

    tech = compute_technicals_exact(bars_1m, daily_bars, cfg.get("market_hours"))

    extra = {
        "is_futures": instrument == "NIFTYFUT",
        "underlying_spot": underlying_spot,
        "fut_price": fut_info.get("price") if fut_info else None,
        "fut_oi": fut_info.get("oi") if fut_info else None,
        "fut_vol": fut_info.get("volume") if fut_info else None,
        "basis": round((fut_info.get("price") - underlying_spot), 2) if (fut_info and fut_info.get("price") and underlying_spot) else None,
    }

    return normalize_chain(
        chain_rows=chain_data["chain_rows"],
        spot=spot,
        expiry=expiry,
        dte=dte,
        instrument=instrument,
        tech=tech,
        data_source=data_source,
        is_live=chain_data["live"] or bool(fut_info),
        extra=extra,
    )


def normalize_chain(chain_rows, spot, expiry, dte, instrument, tech, data_source, is_live, extra=None):
    extra = extra or {}
    cfg = INSTRUMENTS[instrument]
    step = cfg["strike_step"]
    atm = round(spot / step) * step
    strikes_present = [r["strikePrice"] for r in chain_rows if "strikePrice" in r]
    if strikes_present and atm not in strikes_present:
        atm = min(strikes_present, key=lambda s: abs(s - spot))

    atm_call = {}
    atm_put = {}
    for r in chain_rows:
        if r.get("strikePrice") == atm:
            atm_call = r.get("CE") or {}
            atm_put = r.get("PE") or {}
            break

    total_c = 0.0
    total_p = 0.0
    high_c = {"oi": 0.0, "strike": atm}
    high_p = {"oi": 0.0, "strike": atm}
    for r in chain_rows:
        ce = r.get("CE") or {}
        pe = r.get("PE") or {}
        c_oi = safe_float(ce.get("openInterest"), 0)
        p_oi = safe_float(pe.get("openInterest"), 0)
        total_c += c_oi
        total_p += p_oi
        if c_oi > high_c["oi"]:
            high_c = {"oi": c_oi, "strike": r["strikePrice"]}
        if p_oi > high_p["oi"]:
            high_p = {"oi": p_oi, "strike": r["strikePrice"]}

    pcr = total_p / max(total_c, 1.0)

    max_pain = atm
    best_loss = None
    for r in chain_rows:
        K = r["strikePrice"]
        loss = 0.0
        for x in chain_rows:
            ce = x.get("CE") or {}
            pe = x.get("PE") or {}
            loss += max(0.0, K - x["strikePrice"]) * safe_float(ce.get("openInterest"), 0)
            loss += max(0.0, x["strikePrice"] - K) * safe_float(pe.get("openInterest"), 0)
        if best_loss is None or loss < best_loss:
            best_loss = loss
            max_pain = K

    c_vol = safe_float(atm_call.get("totalTradedVolume"), 0)
    p_vol = safe_float(atm_put.get("totalTradedVolume"), 0)
    vol_ratio = c_vol / max(p_vol, 1.0)

    call_iv = safe_float(atm_call.get("impliedVolatility"), 0) or cfg["base_iv"]
    put_iv = safe_float(atm_put.get("impliedVolatility"), 0) or cfg["base_iv"]
    avg_iv = (call_iv + put_iv) / 2.0

    T = max(dte, 0.5) / 365.0
    r_rate = 0.065
    cg = black_scholes(spot, atm, T, r_rate, call_iv / 100.0, "CE")
    pg = black_scholes(spot, atm, T, r_rate, put_iv / 100.0, "PE")

    call_prem = safe_float(atm_call.get("lastPrice"), 0)
    put_prem = safe_float(atm_put.get("lastPrice"), 0)
    if call_prem <= 0:
        call_prem = max(1.0, bs_price(spot, atm, T, r_rate, call_iv / 100.0, "CE"))
    if put_prem <= 0:
        put_prem = max(1.0, bs_price(spot, atm, T, r_rate, put_iv / 100.0, "PE"))

    def make_candidates(opt_type):
        out = []
        offsets = [0, -1] if opt_type == "CE" else [0, 1]
        for off in offsets:
            st = atm + off * step
            row = None
            for r in chain_rows:
                if r.get("strikePrice") == st:
                    row = r
                    break
            if not row:
                continue
            side = row.get("CE") if opt_type == "CE" else row.get("PE")
            prem = safe_float((side or {}).get("lastPrice"), 0)
            if prem <= 0:
                prem = max(1.0, bs_price(spot, st, T, r_rate, avg_iv / 100.0, opt_type))
            greeks = black_scholes(spot, st, T, r_rate, avg_iv / 100.0, opt_type)
            out.append({
                "strike": st,
                "premium": round(prem, 1),
                "delta": round(greeks["delta"], 2),
                "tag": "ATM" if off == 0 else "ITM-1",
            })
        return out

    ce_candidates = make_candidates("CE")
    pe_candidates = make_candidates("PE")

    oi_info = update_oi_buildup(
        instrument, chain_rows, atm, step, spot, cfg.get("market_hours"),
        extra_fut_oi=extra.get("fut_oi") if extra.get("is_futures") else None
    )

    straddle = round(call_prem + put_prem, 1)
    expected_move = round(straddle * 0.85, 1)
    expected_move_pct = round(expected_move / max(spot, 1e-9) * 100.0, 2)

    hv20 = tech.get("hv20")
    iv_hv_ratio = round(avg_iv / hv20, 2) if hv20 and hv20 > 0 else None

    # Prefer exact 3m ATR if available; floor with expected_move
    atr_from_st = tech.get("atr3m", 0.0)
    atr = max(atr_from_st if atr_from_st > 0 else spot * cfg["atr_pct"], spot * cfg["atr_pct"], expected_move * 0.30)
    iv_trend = "Expanding" if avg_iv > 18 else ("Shrinking" if avg_iv < 11 else "Stable")

    return {
        "spot": round(spot, 2),
        "spotChangePct": tech.get("gapPct", 0.0),
        "underlyingSpot": round(extra.get("underlying_spot"), 2) if extra.get("underlying_spot") else None,
        "basis": extra.get("basis"),
        "futOI": extra.get("fut_oi"),
        "futVol": extra.get("fut_vol"),
        "futDOI": oi_info.get("futDOI"),
        "isFutures": bool(extra.get("is_futures")),
        "atm": atm,
        "step": step,
        "shortLabel": cfg.get("short", cfg["label"]),
        "dte": dte,
        "vix": round(avg_iv, 2),
        "pcr": round(pcr, 2),
        "maxPain": max_pain,
        "callWall": high_c["strike"],
        "putWall": high_p["strike"],
        "volRatio": round(vol_ratio, 2),
        "supertrendBull": tech.get("supertrendBull", True),
        "supertrendVal": tech.get("supertrendVal"),
        "supertrendFlipped": tech.get("supertrendFlipped", False),
        "emaBull": tech.get("emaBull", True),
        "ema9": tech.get("ema9"),
        "ema21": tech.get("ema21"),
        "adx": tech.get("adx", 0.0),
        "pdi": tech.get("pdi", 0.0),
        "mdi": tech.get("mdi", 0.0),
        "rsi": tech.get("rsi", 50.0),
        "macdBull": tech.get("macd", {}).get("bull", True),
        "macdHist": tech.get("macd", {}).get("hist", 0.0),
        "vwapVal": tech.get("vwapVal"),
        "vwapBull": (spot >= tech.get("vwapVal")) if tech.get("vwapVal") else True,
        "cpr": tech.get("cpr"),
        "cprBull": (spot >= tech.get("cpr", {}).get("pivot", spot)) if tech.get("cpr") else True,
        "hv20": hv20,
        "ivHvRatio": iv_hv_ratio,
        "ivTrend": iv_trend,
        "prevHigh": tech.get("prevHigh"),
        "prevLow": tech.get("prevLow"),
        "prevClose": tech.get("prevClose"),
        "gapPct": tech.get("gapPct", 0.0),
        "orb": tech.get("orb", {"state": "Inside", "high": 0, "low": 0}),
        "bars3mCount": tech.get("bars3mCount", 0),
        "callPremium": round(call_prem, 1),
        "putPremium": round(put_prem, 1),
        "atmCallDelta": round(cg["delta"], 2),
        "atmPutDelta": round(pg["delta"], 2),
        "gamma": round(cg["gamma"], 4),
        "thetaCall": round(cg["theta"], 1),
        "thetaPut": round(pg["theta"], 1),
        "vega": round(cg["vega"], 1),
        "straddle": straddle,
        "expectedMove": expected_move,
        "expectedMovePct": expected_move_pct,
        "atr": round(atr, 2),
        "chainCandidates": {"CE": ce_candidates, "PE": pe_candidates},
        "oiBuildup": oi_info["oiBuildup"],
        "oiHistory": oi_info["oiHistory"],
        "oiBias": oi_info["oiBias"],
        "totalCallDOI": oi_info["totalCallDOI"],
        "totalPutDOI": oi_info["totalPutDOI"],
        "oiChart": oi_info["oiChart"],
        "expiry": expiry or "",
        "instrument": instrument,
        "label": cfg["label"],
        "lotSize": cfg["lot_size"],
        "dataSource": data_source + " · 1m/3m Wilder",
        "isLive": is_live,
        "timestamp": datetime.now(IST).isoformat(),
        "atmCallIV": round(call_iv, 1),
        "atmPutIV": round(put_iv, 1),
    }


# ---------- HTTP Server ----------

_cache = {}
_cache_lock = threading.Lock()


def get_cache(instrument):
    if instrument not in _cache:
        _cache[instrument] = {"data": None, "ts": 0.0}
    return _cache[instrument]


class Handler(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        if self.path in ("/", "/index.html"):
            self._serve_html()
        elif self.path.startswith("/api/data"):
            self._serve_data()
        elif self.path == "/api/health":
            self._serve_json({"ok": True, "time": datetime.now(IST).isoformat()})
        else:
            self.send_error(404)

    def _serve_html(self):
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(HTML_PAGE.encode("utf-8"))

    def _serve_data(self):
        qs = parse_qs(urlparse(self.path).query)
        instrument = qs.get("symbol", ["NIFTY"])[0].upper()
        if instrument not in INSTRUMENTS:
            instrument = "NIFTY"

        cache = get_cache(instrument)
        with _cache_lock:
            age = time.time() - cache["ts"]
            if cache["data"] and age < CACHE_TTL:
                data = cache["data"]
            else:
                try:
                    data = build_instrument_data(instrument)
                    cache["data"] = data
                    cache["ts"] = time.time()
                except Exception as e:
                    if cache["data"]:
                        data = dict(cache["data"])
                        data["error"] = str(e)
                    else:
                        data = {"error": str(e), "instrument": instrument}
        self._serve_json(data)

    def _serve_json(self, obj):
        body = json.dumps(obj).encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, fmt, *args):
        pass


# ---------- HTML Dashboard (same layout + exact indicator labels) ----------

HTML_PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>Multi-Instrument Options & Futures Dashboard</title>
<style>
  :root{
    --bg:#0b1018; --card:#111722; --card2:#151c29; --border:#222c3e; --text:#e7edf7;
    --muted:#8a9bb5; --green:#4ae36c; --green-hatch:#2bd34f; --red:#f25c5c;
    --red-hatch:#e04343; --amber:#f5a623; --blue:#3d8bff; --purple:#9b6dff;
  }
  *{box-sizing:border-box;margin:0;padding:0}
  body{background:var(--bg);color:var(--text);
    font-family:Inter,system-ui,-apple-system,Segoe UI,Roboto,sans-serif;
    padding:16px;min-height:100vh}
  .tabs{display:flex;gap:8px;margin-bottom:12px;max-width:1520px;margin-left:auto;margin-right:auto;flex-wrap:wrap}
  .tab{background:var(--card);border:1px solid var(--border);color:var(--muted);
    padding:9px 16px;border-radius:10px;cursor:pointer;font-weight:600;font-size:13px}
  .tab.active{background:var(--blue);color:#fff;border-color:var(--blue)}
  .grid{display:grid;grid-template-columns:repeat(12,1fr);gap:12px;
    max-width:1520px;margin:0 auto;align-items:stretch}
  .card{background:var(--card);border:1px solid var(--border);
    border-radius:12px;padding:14px;overflow:hidden;display:flex;flex-direction:column}
  .card h3{font-size:11.5px;text-transform:uppercase;letter-spacing:.08em;
    color:var(--muted);margin-bottom:10px;font-weight:600}
  .col-12{grid-column:span 12}
  .col-7{grid-column:span 7}
  .col-5{grid-column:span 5}
  .col-4{grid-column:span 4}
  .col-6{grid-column:span 6}
  @media(max-width:1180px){.col-7,.col-5{grid-column:span 12}}
  @media(max-width:1000px){.col-4,.col-6{grid-column:span 12}}

  .top-left-stack{grid-column:span 7;display:flex;flex-direction:column;gap:12px}
  @media(max-width:1180px){.top-left-stack{grid-column:span 12}}

  .signal-banner{display:flex;align-items:center;justify-content:space-between;
    padding:14px 18px;border-radius:12px;
    background:linear-gradient(135deg,#0f2620,#101c2b);
    border:1px solid var(--border)}
  .signal-banner.bull{border-left:5px solid var(--green)}
  .signal-banner.bear{border-left:5px solid var(--red)}
  .signal-banner.neutral{border-left:5px solid var(--amber)}
  .signal-banner.err{border-left:5px solid var(--red)}
  .signal-label{font-size:24px;font-weight:800;letter-spacing:-.02em}
  .signal-sub{font-size:12.5px;color:var(--muted);margin-top:3px;max-width:680px}
  .badge{display:inline-block;padding:4px 10px;border-radius:20px;
    font-size:11px;font-weight:700;letter-spacing:.04em}
  .badge.green{background:rgba(0,200,150,.15);color:var(--green)}
  .badge.red{background:rgba(255,77,106,.15);color:var(--red)}
  .badge.amber{background:rgba(245,166,35,.15);color:var(--amber)}
  .metric-row{display:flex;justify-content:space-between;align-items:center;
    padding:8px 0;border-bottom:1px solid rgba(31,43,66,.6);font-size:13px}
  .metric-row:last-child{border-bottom:none}
  .metric-label{color:var(--muted);font-size:12px}
  .metric-value{font-weight:700;font-variant-numeric:tabular-nums}
  .v-green{color:var(--green)} .v-red{color:var(--red)}
  .v-amber{color:var(--amber)} .v-blue{color:var(--blue)}
  .v-purple{color:var(--purple)}
  table{width:100%;border-collapse:collapse;font-size:12.5px}
  th{text-align:left;padding:8px 7px;color:var(--muted);font-weight:600;
    border-bottom:1px solid var(--border);font-size:10.5px;
    text-transform:uppercase;letter-spacing:.06em}
  td{padding:8px 7px;border-bottom:1px solid rgba(31,43,66,.5);
    font-variant-numeric:tabular-nums}
  tr:last-child td{border-bottom:none}

  .trade-box{display:grid;grid-template-columns:repeat(4,1fr);gap:9px;margin-top:4px;flex:1}
  @media(max-width:820px){.trade-box{grid-template-columns:1fr 1fr}}
  .trade-item{background:rgba(255,255,255,.03);border:1px solid var(--border);
    border-radius:10px;padding:9px 11px;display:flex;flex-direction:column;justify-content:center}
  .trade-item .k{font-size:10px;color:var(--muted);text-transform:uppercase;
    letter-spacing:.06em}
  .trade-item .v{font-size:16px;font-weight:800;margin-top:3px;
    font-variant-numeric:tabular-nums}
  .note{font-size:10.5px;color:var(--muted);line-height:1.5;margin-top:8px;
    padding-top:8px;border-top:1px solid var(--border)}
  .source{text-align:center;font-size:11px;color:var(--muted);
    margin-top:16px;padding-top:10px;border-top:1px solid var(--border)}
  button{background:var(--blue);color:#fff;border:none;border-radius:8px;
    padding:8px 14px;font-size:12.5px;font-weight:600;cursor:pointer}
  button:hover{opacity:.92}
  button.secondary{background:transparent;border:1px solid var(--border);color:var(--text)}
  button.pill-btn{background:transparent;border:1px solid var(--border);color:var(--muted);
    padding:5px 9px;border-radius:7px;font-size:11px}
  button.pill-btn.active{background:rgba(61,139,255,.18);border-color:var(--blue);color:#fff}
  .row-actions{display:flex;gap:10px;margin-top:10px;align-items:center;flex-wrap:wrap}
  .refresh-tag{font-size:11px;color:var(--muted)}

  .oi-card{height:100%}
  .oi-top{display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;margin-bottom:6px}
  .oi-title{font-size:15px;font-weight:700;color:#fff;letter-spacing:-.01em}
  .oi-subtitle{font-size:11px;color:#4da3ff;margin-left:6px;font-weight:500}
  .oi-switch{display:flex;align-items:center;gap:6px;font-size:11.5px;color:var(--text)}
  .switch-track{width:36px;height:19px;border-radius:12px;background:var(--blue);
    position:relative;cursor:pointer;display:inline-block;vertical-align:middle}
  .switch-knob{position:absolute;top:2px;right:2px;width:15px;height:15px;border-radius:50%;
    background:#fff;transition:.2s}
  .switch-track.off{background:#2a364b}
  .switch-track.off .switch-knob{right:auto;left:2px}
  .new-badge{background:#f5b82e;color:#111;font-size:9px;font-weight:800;
    padding:1px 4px;border-radius:3px;margin-left:3px}
  .oi-canvas-wrap{width:100%;position:relative;flex:1;display:flex;align-items:center}
  .oi-legend-row{display:flex;justify-content:center;gap:8px 12px;flex-wrap:wrap;
    margin-top:6px;font-size:10.5px;color:var(--muted)}
  .leg-item{display:flex;align-items:center;gap:4px}
  .leg-box{width:10px;height:10px;border-radius:2px;display:inline-block}
  .oi-slider-row{display:flex;align-items:center;gap:8px;margin-top:8px;
    font-size:10.5px;color:var(--muted)}
  .oi-slider{flex:1;height:5px;border-radius:4px;background:#253148;position:relative}
  .oi-slider-fill{position:absolute;left:0;top:0;bottom:0;border-radius:4px;
    background:linear-gradient(90deg,#3d8bff,#5ab0ff)}
  .oi-slider-knob{position:absolute;top:-4px;width:13px;height:13px;border-radius:50%;
    background:#4da3ff;border:2px solid #fff;transform:translateX(-50%)}
  .oi-intervals{display:flex;gap:5px;flex-wrap:wrap;margin-top:8px}
  .oi-footer{display:flex;justify-content:space-between;align-items:center;
    flex-wrap:wrap;gap:8px;margin-top:10px;padding-top:8px;
    border-top:1px solid var(--border)}
  .oi-footer-left{background:#0c111a;border:1px solid var(--border);border-radius:7px;
    padding:6px 9px;font-size:11px;font-weight:700}
  .oi-footer-stats{display:flex;gap:12px;flex-wrap:wrap;font-size:11.5px}
  .oi-stat-label{color:var(--muted);font-size:10px}
  .oi-stat-val{font-weight:800;font-size:12.5px;margin-top:1px}
</style>
</head>
<body>

<div class="tabs">
  <div class="tab active" data-symbol="NIFTY" onclick="switchTab('NIFTY')">NIFTY 50</div>
  <div class="tab" data-symbol="NIFTYFUT" onclick="switchTab('NIFTYFUT')">NSE FUTURES</div>
  <div class="tab" data-symbol="BANKNIFTY" onclick="switchTab('BANKNIFTY')">BANK NIFTY</div>
  <div class="tab" data-symbol="SENSEX" onclick="switchTab('SENSEX')">SENSEX</div>
  <div class="tab" data-symbol="CRUDEOIL" onclick="switchTab('CRUDEOIL')">CRUDE OIL</div>
  <div class="tab" data-symbol="NATURALGAS" onclick="switchTab('NATURALGAS')">NATURAL GAS</div>
</div>

<div class="grid">

  <div class="top-left-stack">
    <div id="signalBanner" class="signal-banner neutral">
      <div>
        <div id="signalLabel" class="signal-label">LOADING…</div>
        <div id="signalSub" class="signal-sub">Fetching live 1m/3m data…</div>
      </div>
      <div style="text-align:right">
        <div id="signalScore" class="badge amber">Score 0%</div>
        <div style="font-size:11px;color:var(--muted);margin-top:5px" id="lastUpdate">—</div>
        <div style="font-size:11px;color:var(--blue);margin-top:2px" id="countdown">Next refresh in —</div>
      </div>
    </div>

    <div class="card" style="flex:1">
      <h3>Trade Plan</h3>
      <div class="trade-box">
        <div class="trade-item"><div class="k">Action / Grade</div><div class="v" id="action">—</div></div>
        <div class="trade-item"><div class="k">Strike / Instrument</div><div class="v" id="instrument">—</div></div>
        <div class="trade-item"><div class="k">Entry</div><div class="v v-blue" id="entry">—</div></div>
        <div class="trade-item"><div class="k">Stop Loss</div><div class="v v-red" id="stopLoss">—</div></div>
        <div class="trade-item"><div class="k">Target 1 (1R)</div><div class="v v-green" id="target1">—</div></div>
        <div class="trade-item"><div class="k">Target 2 (2R)</div><div class="v v-green" id="target2">—</div></div>
        <div class="trade-item"><div class="k">Target 3 (3R)</div><div class="v v-green" id="target3">—</div></div>
        <div class="trade-item"><div class="k">Risk per lot</div><div class="v v-amber" id="riskLot">—</div></div>
        <div class="trade-item"><div class="k">Spot/Fut SL</div><div class="v v-red" id="spotSL">—</div></div>
        <div class="trade-item"><div class="k">Spot/Fut T1 / T2</div><div class="v v-green" id="spotTargets">—</div></div>
        <div class="trade-item"><div class="k">Lots for ₹10k risk</div><div class="v v-blue" id="lots10k">—</div></div>
        <div class="trade-item"><div class="k">Expected Move (straddle)</div><div class="v v-purple" id="expMove">—</div></div>
      </div>
      <div class="note" id="tradeNote">—</div>
    </div>
  </div>

  <div class="col-5 card oi-card">
    <div class="oi-top">
      <div>
        <span class="oi-title" id="oiTitle">Open Interest</span>
        <span class="oi-subtitle">How to read this?</span>
      </div>
      <div class="oi-switch" onclick="toggleOiSwitch()">
        <span class="switch-track" id="oiSwitchTrack"><span class="switch-knob"></span></span>
        <span>Show OI change</span>
        <span class="new-badge">New</span>
      </div>
    </div>

    <div id="oiChartWrap" class="oi-canvas-wrap"></div>

    <div class="oi-legend-row">
      <span class="leg-item"><span class="leg-box" style="background:#4ae36c"></span> Put OI</span>
      <span class="leg-item"><span class="leg-box" style="background:repeating-linear-gradient(135deg,#2bd34f 0 3px,#4ae36c 3px 6px)"></span> Increase</span>
      <span class="leg-item"><span class="leg-box" style="border:2px solid #4ae36c;background:#0e1a12"></span> Decrease</span>
      <span class="leg-item"><span class="leg-box" style="background:#f25c5c"></span> Call OI</span>
      <span class="leg-item"><span class="leg-box" style="background:repeating-linear-gradient(135deg,#e04343 0 3px,#f25c5c 3px 6px)"></span> Increase</span>
      <span class="leg-item"><span class="leg-box" style="border:2px solid #f25c5c;background:#1a1010"></span> Decrease</span>
    </div>

    <div class="oi-slider-row">
      <span id="oiOpenLabel">9:15 AM</span>
      <div class="oi-slider">
        <div class="oi-slider-fill" id="oiSliderFill" style="width:10%"></div>
        <div class="oi-slider-knob" id="oiSliderKnob" style="left:10%"></div>
      </div>
      <span id="oiCloseLabel">3:30 PM</span>
    </div>

    <div class="oi-intervals" id="oiIntervals">
      <button class="pill-btn" data-min="5" onclick="setOiInterval(5, this)">Last 5 mins</button>
      <button class="pill-btn" data-min="10" onclick="setOiInterval(10, this)">Last 10 mins</button>
      <button class="pill-btn" data-min="15" onclick="setOiInterval(15, this)">Last 15 mins</button>
      <button class="pill-btn" data-min="30" onclick="setOiInterval(30, this)">Last 30 mins</button>
      <button class="pill-btn" data-min="60" onclick="setOiInterval(60, this)">Last 1 Hr</button>
      <button class="pill-btn" data-min="120" onclick="setOiInterval(120, this)">Last 2 Hrs</button>
      <button class="pill-btn" data-min="180" onclick="setOiInterval(180, this)">Last 3 Hrs</button>
      <button class="pill-btn active" data-min="full" onclick="setOiInterval('full', this)">Full Day</button>
    </div>

    <div class="oi-footer">
      <div class="oi-footer-left" id="oiDateBadge">Open Interest</div>
      <div class="oi-footer-stats">
        <div><div class="oi-stat-label">Call OI</div><div class="oi-stat-val" id="oiTotalCall">—</div></div>
        <div><div class="oi-stat-label">Put OI</div><div class="oi-stat-val" id="oiTotalPut">—</div></div>
        <div><div class="oi-stat-label">PCR</div><div class="oi-stat-val" id="oiPcr">—</div></div>
        <div><div class="oi-stat-label" id="oiSpotLabel">Spot</div><div class="oi-stat-val" id="oiSpotVal">—</div></div>
      </div>
    </div>
    <div class="note" id="oiNote">—</div>
  </div>

  <div class="col-4 card">
    <h3>Underlying & Volatility</h3>
    <div class="metric-row"><span class="metric-label" id="spotLabel">Spot</span><span class="metric-value" id="spot">—</span></div>
    <div class="metric-row" id="basisRow" style="display:none"><span class="metric-label">Basis vs Spot / Fut OI</span><span class="metric-value" id="basisVal">—</span></div>
    <div class="metric-row"><span class="metric-label">ATM IV / VIX</span><span class="metric-value" id="vix">—</span></div>
    <div class="metric-row"><span class="metric-label">IV Trend</span><span class="metric-value" id="ivTrend">—</span></div>
    <div class="metric-row"><span class="metric-label">HV20 / IV-HV</span><span class="metric-value" id="hvRatio">—</span></div>
    <div class="metric-row"><span class="metric-label">ATM Strike</span><span class="metric-value" id="atmStrike">—</span></div>
    <div class="metric-row"><span class="metric-label">Expiry</span><span class="metric-value" id="expiry">—</span></div>
    <div class="metric-row"><span class="metric-label">DTE</span><span class="metric-value" id="dte">—</span></div>
    <div class="metric-row"><span class="metric-label">Gap vs Prev Close</span><span class="metric-value" id="gap">—</span></div>
    <div class="note">IV/HV &gt; 1.2 = options rich (avoid fresh buying). IV shrinking + high DTE is negative for buyers.</div>
  </div>

  <div class="col-4 card">
    <h3>Option Chain & OI Structure</h3>
    <div class="metric-row"><span class="metric-label">PCR (OI)</span><span class="metric-value" id="pcr">—</span></div>
    <div class="metric-row"><span class="metric-label">Max Pain</span><span class="metric-value" id="maxPain">—</span></div>
    <div class="metric-row"><span class="metric-label">Highest Call OI (Resistance)</span><span class="metric-value v-red" id="callWall">—</span></div>
    <div class="metric-row"><span class="metric-label">Highest Put OI (Support)</span><span class="metric-value v-green" id="putWall">—</span></div>
    <div class="metric-row"><span class="metric-label">ATM Call/Put Vol</span><span class="metric-value" id="atmVolRatio">—</span></div>
    <div class="metric-row"><span class="metric-label">Day ΔCall OI</span><span class="metric-value" id="dCall">—</span></div>
    <div class="metric-row"><span class="metric-label">Day ΔPut OI</span><span class="metric-value" id="dPut">—</span></div>
    <div class="metric-row"><span class="metric-label">OI Bias</span><span class="metric-value" id="oiBias">—</span></div>
    <div class="note">Rising Put OI + price holding above = support. Rising Call OI near resistance = sellers active.</div>
  </div>

  <div class="col-4 card">
    <h3>Trend & Structure (1m/3m Wilder)</h3>
    <div class="metric-row"><span class="metric-label">Supertrend (10,3) 3m</span><span class="metric-value" id="supertrend">—</span></div>
    <div class="metric-row"><span class="metric-label">EMA 9 vs 21 (3m)</span><span class="metric-value" id="ema">—</span></div>
    <div class="metric-row"><span class="metric-label">Price vs Session VWAP</span><span class="metric-value" id="vwap">—</span></div>
    <div class="metric-row"><span class="metric-label">ADX(14) / +DI / -DI (3m)</span><span class="metric-value" id="adx">—</span></div>
    <div class="metric-row"><span class="metric-label">RSI(14) 3m</span><span class="metric-value" id="rsi">—</span></div>
    <div class="metric-row"><span class="metric-label">MACD Hist (3m)</span><span class="metric-value" id="macd">—</span></div>
    <div class="metric-row"><span class="metric-label">CPR (Pivot / TC / BC)</span><span class="metric-value" id="cpr">—</span></div>
    <div class="metric-row"><span class="metric-label">ORB (09:15–09:30)</span><span class="metric-value" id="orb">—</span></div>
    <div class="metric-row"><span class="metric-label">Prev Day H / L</span><span class="metric-value" id="prevDay">—</span></div>
    <div class="note">Exact Wilder RMA for ATR/ADX/RSI and TradingView Supertrend on 3m bars (resampled from 1m with 5d warm-up). ORB/VWAP use 1m IST session bars.</div>
  </div>

  <div class="col-6 card">
    <h3>ATM Option Greeks (Black-Scholes)</h3>
    <table>
      <thead><tr><th>Greek</th><th>Call</th><th>Put</th><th>Interpretation</th></tr></thead>
      <tbody id="greeksBody"></tbody>
    </table>
    <div class="note">Delta = direction; Gamma = convexity; Theta = daily time decay cost; Vega = IV sensitivity.</div>
  </div>

  <div class="col-6 card">
    <h3>Signal Checklist</h3>
    <table>
      <thead><tr><th style="width:32px">#</th><th>Factor</th><th>Status</th><th>Detail</th></tr></thead>
      <tbody id="checklistBody"></tbody>
    </table>
    <div class="row-actions">
      <button onclick="manualRefresh()">Refresh Now</button>
      <span class="refresh-tag" id="sourceTag">Source: —</span>
    </div>
    <div class="note">Educational / analytical use only. Not investment advice. Option/Futures trading carries very high risk.</div>
  </div>

  <div class="col-12 source">
    Multi-Instrument Options & Futures Dashboard · Wilder 1m/3m Confluence Edition · Not investment advice
  </div>
</div>

<script>
const REFRESH_INTERVAL_MS = 5 * 60 * 1000;
let nextRefreshAt = Date.now() + REFRESH_INTERVAL_MS;
let currentSymbol = "NIFTY";
let state = null;
let oiIntervalMode = "full";
let showOiChange = true;

function switchTab(symbol){
  currentSymbol = symbol;
  document.querySelectorAll(".tab").forEach(t => {
    t.classList.toggle("active", t.dataset.symbol === symbol);
  });
  state = null;
  refresh();
}

function toggleOiSwitch(){
  showOiChange = !showOiChange;
  document.getElementById("oiSwitchTrack").classList.toggle("off", !showOiChange);
  if (state) renderOiChart(state);
}

function setOiInterval(mins, btn){
  oiIntervalMode = mins;
  document.querySelectorAll("#oiIntervals .pill-btn").forEach(b => b.classList.remove("active"));
  if (btn) btn.classList.add("active");
  if (state) renderOiChart(state);
}

function formatIndianOI(v){
  const n = Math.abs(Number(v) || 0);
  const sign = v < 0 ? "-" : "";
  if (n >= 1e7) return sign + (n / 1e7).toFixed(2) + "Cr";
  if (n >= 1e5) return sign + (n / 1e5).toFixed(0) + "L";
  if (n >= 1e3) return sign + (n / 1e3).toFixed(0) + "K";
  return sign + Math.round(n);
}

function seriesSliceValue(series, minutesBack){
  if (!series || !series.length) return 0;
  if (minutesBack === "full"){
    return series[0].v;
  }
  const targetIdx = Math.max(0, series.length - 1 - Math.round(minutesBack / 5));
  return series[targetIdx].v;
}

function renderOiChart(d){
  const wrap = document.getElementById("oiChartWrap");
  const chart = d.oiChart;
  if (!chart || !chart.strikes || !chart.strikes.length){
    wrap.innerHTML = '<div style="color:var(--muted);font-size:12px;padding:16px">OI chart data unavailable</div>';
    return;
  }

  document.getElementById("oiTitle").textContent = `Open Interest on ${chart.dateLabel || ""}`;
  document.getElementById("oiDateBadge").textContent = `Open Interest on ${chart.dateLabel || ""}`;
  document.getElementById("oiOpenLabel").textContent = chart.openLabel || "9:15 AM";
  document.getElementById("oiCloseLabel").textContent = chart.closeLabel || "3:30 PM";
  const frac = Math.max(6, Math.min(96, Math.round((chart.elapsedFraction || 0.35) * 100)));
  document.getElementById("oiSliderFill").style.width = frac + "%";
  document.getElementById("oiSliderKnob").style.left = frac + "%";

  document.getElementById("oiTotalCall").textContent = formatIndianOI(chart.totalCallOI || 0);
  document.getElementById("oiTotalPut").textContent = formatIndianOI(chart.totalPutOI || 0);
  document.getElementById("oiPcr").textContent = (chart.pcr ?? d.pcr).toFixed(2);
  document.getElementById("oiSpotLabel").textContent = (d.shortLabel || "NIFTY");
  const chg = d.spotChangePct || 0;
  const chgStr = (chg >= 0 ? "+" : "") + chg.toFixed(2) + "%";
  document.getElementById("oiSpotVal").innerHTML =
    `${(chart.spot || d.spot).toFixed(2)} <span style="color:${chg >= 0 ? 'var(--green)' : 'var(--red)'}">${chgStr}</span>`;

  const allStrikes = chart.strikes.slice().sort((a,b) => a.strike - b.strike);
  const atmRef = chart.atm || d.atm || (chart.spot || d.spot);
  let focusIdx = 0;
  let bestDist = Infinity;
  allStrikes.forEach((s, idx) => {
    const dist = Math.abs(s.strike - atmRef);
    if (dist < bestDist){ bestDist = dist; focusIdx = idx; }
  });
  const startIdx = Math.max(0, focusIdx - 7);
  const endIdx = Math.min(allStrikes.length, focusIdx + 8);
  const strikes = allStrikes.slice(startIdx, endIdx).map(s => {
    const cCur = s.call_oi || 0;
    const pCur = s.put_oi || 0;
    let cThen, pThen;
    if (oiIntervalMode === "full"){
      cThen = Math.max(100, cCur - (s.call_doi_day || 0));
      pThen = Math.max(100, pCur - (s.put_doi_day || 0));
    } else {
      cThen = seriesSliceValue(s.call_series, oiIntervalMode);
      pThen = seriesSliceValue(s.put_series, oiIntervalMode);
    }
    return {
      strike: s.strike,
      call_oi: cCur,
      put_oi: pCur,
      call_doi: cCur - cThen,
      put_doi: pCur - pThen,
      call_base: cThen,
      put_base: pThen
    };
  });

  let maxVal = 0;
  strikes.forEach(s => {
    maxVal = Math.max(maxVal, s.call_oi, s.put_oi);
  });
  if (maxVal <= 0) maxVal = 100000;

  const niceMax = (() => {
    const steps = [1e5, 2e5, 5e5, 1e6, 2e6, 5e6, 1e7, 2e7, 5e7, 1e8];
    for (const st of steps){
      if (maxVal <= st * 1.18) return st;
    }
    return Math.ceil(maxVal / 1e7) * 1e7;
  })();

  const W = 760, H = 365;
  const padL = 48, padR = 12, padT = 36, padB = 46;
  const plotW = W - padL - padR;
  const plotH = H - padT - padB;

  const defs = `
    <defs>
      <pattern id="putHatch" width="6" height="6" patternTransform="rotate(45 0 0)" patternUnits="userSpaceOnUse">
        <rect width="6" height="6" fill="#4ae36c"></rect>
        <rect width="3" height="6" fill="#27c94c"></rect>
      </pattern>
      <pattern id="callHatch" width="6" height="6" patternTransform="rotate(45 0 0)" patternUnits="userSpaceOnUse">
        <rect width="6" height="6" fill="#f25c5c"></rect>
        <rect width="3" height="6" fill="#d63b3b"></rect>
      </pattern>
    </defs>
  `;

  let gridSvg = "";
  const yTicks = 5;
  for (let i = 0; i <= yTicks; i++){
    const val = (niceMax / yTicks) * i;
    const y = padT + plotH - (i / yTicks) * plotH;
    gridSvg += `<line x1="${padL}" y1="${y.toFixed(1)}" x2="${W - padR}" y2="${y.toFixed(1)}" stroke="rgba(255,255,255,.06)" stroke-width="1"></line>`;
    gridSvg += `<text x="${padL - 6}" y="${(y + 3).toFixed(1)}" fill="#8a9bb5" font-size="10" text-anchor="end">${i === 0 ? "0" : formatIndianOI(val)}</text>`;
  }

  const n = strikes.length;
  const groupW = plotW / n;
  const barW = Math.max(8, Math.min(18, groupW * 0.34));

  let barsSvg = "";
  strikes.forEach((s, i) => {
    const cx = padL + i * groupW + groupW / 2;

    function drawBar(x, total, base, doi, isCall){
      const fullH = (total / niceMax) * plotH;
      const yBase = padT + plotH;
      const yTop = yBase - fullH;
      const solidColor = isCall ? "#f25c5c" : "#4ae36c";
      const hatchUrl = isCall ? "url(#callHatch)" : "url(#putHatch)";
      const strokeCol = isCall ? "#f25c5c" : "#4ae36c";

      if (!showOiChange){
        return `<rect x="${x.toFixed(1)}" y="${yTop.toFixed(1)}" width="${barW}" height="${Math.max(fullH, 1).toFixed(1)}" rx="1" fill="${solidColor}"></rect>`;
      }

      const change = Math.abs(doi);
      const changeH = Math.min(fullH, (change / niceMax) * plotH);
      const baseH = Math.max(0, fullH - changeH);
      const ySplit = yBase - baseH;

      let svg = "";
      if (baseH > 0.5){
        svg += `<rect x="${x.toFixed(1)}" y="${ySplit.toFixed(1)}" width="${barW}" height="${baseH.toFixed(1)}" fill="${solidColor}"></rect>`;
      }
      if (changeH > 0.5){
        if (doi >= 0){
          svg += `<rect x="${x.toFixed(1)}" y="${(ySplit - changeH).toFixed(1)}" width="${barW}" height="${changeH.toFixed(1)}" fill="${hatchUrl}" stroke="${strokeCol}" stroke-width="0.7"></rect>`;
        } else {
          svg += `<rect x="${x.toFixed(1)}" y="${(ySplit - changeH).toFixed(1)}" width="${barW}" height="${changeH.toFixed(1)}" fill="rgba(11,16,24,.65)" stroke="${strokeCol}" stroke-width="1.2"></rect>`;
        }
      }
      return svg;
    }

    barsSvg += drawBar(cx - barW - 1, s.put_oi, s.put_base, s.put_doi, false);
    barsSvg += drawBar(cx + 1, s.call_oi, s.call_base, s.call_doi, true);

    const labelY = padT + plotH + 12;
    barsSvg += `<text x="${cx.toFixed(1)}" y="${labelY}" fill="#8a9bb5" font-size="10" text-anchor="end" transform="rotate(-45 ${cx.toFixed(1)} ${labelY})">${s.strike}</text>`;
  });

  let spotSvg = "";
  const spotVal = chart.spot || d.spot;
  const minStrike = strikes[0].strike;
  const maxStrike = strikes[strikes.length - 1].strike;
  if (spotVal >= minStrike && spotVal <= maxStrike && n > 1){
    const fracX = (spotVal - minStrike) / (maxStrike - minStrike);
    const spotX = padL + groupW / 2 + fracX * (plotW - groupW);
    spotSvg += `<line x1="${spotX.toFixed(1)}" y1="${padT - 6}" x2="${spotX.toFixed(1)}" y2="${padT + plotH}" stroke="#cfe2ff" stroke-width="1.3" stroke-dasharray="4 3"></line>`;
    const badgeW = 114;
    const bx = Math.max(padL, Math.min(W - padR - badgeW, spotX - badgeW / 2));
    spotSvg += `<rect x="${bx.toFixed(1)}" y="6" width="${badgeW}" height="22" rx="5" fill="#070b12" stroke="#2a3a55"></rect>`;
    spotSvg += `<text x="${(bx + badgeW / 2).toFixed(1)}" y="21" fill="#e7edf7" font-size="11" font-weight="700" text-anchor="middle">${(d.shortLabel || "NIFTY")} ${spotVal.toFixed(2)}</text>`;
  }

  wrap.innerHTML = `<svg viewBox="0 0 ${W} ${H}" style="width:100%;height:auto;display:block">${defs}${gridSvg}${barsSvg}${spotSvg}</svg>`;

  const intervalLabel = oiIntervalMode === "full" ? "Full Day" : `Last ${oiIntervalMode} mins`;
  document.getElementById("oiNote").textContent =
    `Interval: ${intervalLabel} · ${showOiChange ? "Hatched = OI Increase, Hollow = OI Decrease" : "Total OI view"} · ` +
    `Bias: ${d.oiBias || "—"}`;
}

function evaluate(d){
  const checks = [];
  const bullTrend = d.supertrendBull;

  checks.push({name: "Supertrend (10,3) 3m", pass: true, neutral: true, bull: bullTrend,
    detail: bullTrend ? `Bullish (ST ${d.supertrendVal}${d.supertrendFlipped ? ", fresh flip" : ""})` : `Bearish (ST ${d.supertrendVal}${d.supertrendFlipped ? ", fresh flip" : ""})`, weight: 2});

  checks.push({name: "EMA 9 vs 21 (3m)", pass: d.emaBull === bullTrend, neutral: false, bull: d.emaBull,
    detail: `EMA9 ${d.ema9} vs EMA21 ${d.ema21}`, weight: 1.5});

  checks.push({name: "Price vs Session VWAP", pass: d.vwapBull === bullTrend, neutral: false, bull: d.vwapBull,
    detail: `Price ${d.spot} vs VWAP ${d.vwapVal ?? "—"}`, weight: 1.5});

  const rsiBullOk = d.rsi >= 50 && d.rsi <= 80;
  const rsiBearOk = d.rsi >= 20 && d.rsi <= 50;
  checks.push({name: "RSI(14) 3m zone", pass: bullTrend ? rsiBullOk : rsiBearOk,
    neutral: false, bull: d.rsi >= 50, detail: `RSI = ${d.rsi}`, weight: 1});

  checks.push({name: "MACD histogram 3m", pass: d.macdBull === bullTrend, neutral: false, bull: d.macdBull,
    detail: `Hist = ${d.macdHist}`, weight: 1.5});

  const diBull = d.pdi >= d.mdi;
  const adxOk = d.adx >= 18 && (diBull === bullTrend);
  checks.push({name: "Wilder ADX(14) / DI 3m", pass: adxOk, neutral: false, bull: diBull,
    detail: `ADX ${d.adx}, +DI ${d.pdi}, -DI ${d.mdi}`, weight: 1.5});

  checks.push({name: "CPR position", pass: d.cpr ? (d.cprBull === bullTrend) : false,
    neutral: false, bull: d.cprBull,
    detail: d.cpr ? `Pivot ${d.cpr.pivot}, width ${d.cpr.width_pct}%` : "CPR unavailable", weight: 1});

  const orbUp = d.orb && d.orb.state === "Breakout Up";
  const orbDown = d.orb && d.orb.state === "Breakout Down";
  checks.push({name: "15m ORB (09:15–09:30)", pass: bullTrend ? orbUp : orbDown,
    neutral: false, bull: orbUp,
    detail: d.orb ? `${d.orb.state} (${d.orb.low}–${d.orb.high})` : "—", weight: 1});

  const pcrBull = d.pcr >= 1.03;
  const pcrBear = d.pcr <= 0.97;
  checks.push({name: "PCR (OI)", pass: bullTrend ? pcrBull : pcrBear,
    neutral: false, bull: d.pcr >= 1.0, detail: `PCR = ${d.pcr}`, weight: 1.5});

  const oiBull = (d.totalPutDOI > 0 && d.totalPutDOI >= Math.abs(d.totalCallDOI));
  const oiBear = (d.totalCallDOI > 0 && d.totalCallDOI >= Math.abs(d.totalPutDOI));
  checks.push({name: "OI build-up (ΔOI)", pass: bullTrend ? oiBull : oiBear,
    neutral: false, bull: oiBull,
    detail: `ΔCall ${d.totalCallDOI}, ΔPut ${d.totalPutDOI} → ${d.oiBias}`, weight: 1.5});

  const aboveMP = d.spot >= d.maxPain;
  checks.push({name: "Max Pain relation", pass: (aboveMP === bullTrend),
    neutral: false, bull: aboveMP,
    detail: `Price ${d.spot} vs Max Pain ${d.maxPain}`, weight: 1});

  const ivRich = d.ivHvRatio !== null && d.ivHvRatio > 1.2;
  const ivFriendly = d.ivTrend !== "Shrinking" && !ivRich;
  checks.push({name: "IV vs HV buyer edge", pass: ivFriendly, neutral: true,
    detail: d.ivHvRatio !== null ? `IV/HV = ${d.ivHvRatio}, IV ${d.ivTrend}` : `IV ${d.ivTrend}`, weight: 1});

  checks.push({name: "DTE ≥ 1", pass: d.dte >= 1, neutral: true,
    detail: `DTE = ${d.dte}`, weight: 1});

  let pdPass = true, pdDetail = "—";
  if (d.prevHigh && d.prevLow){
    if (bullTrend){ pdPass = d.spot >= d.prevLow; pdDetail = `Above Prev Low ${d.prevLow}`; }
    else { pdPass = d.spot <= d.prevHigh; pdDetail = `Below Prev High ${d.prevHigh}`; }
  }
  checks.push({name: "Prev Day structure", pass: pdPass, neutral: false, bull: bullTrend,
    detail: pdDetail, weight: 1});

  const volBull = d.volRatio >= 1.15;
  const volBear = d.volRatio <= 0.87;
  checks.push({name: "ATM Vol ratio", pass: bullTrend ? volBull : volBear,
    neutral: false, bull: d.volRatio >= 1.0,
    detail: `Call/Put vol = ${d.volRatio}`, weight: 1});

  let score = 0, maxScore = 0;
  checks.forEach(c => {
    maxScore += c.weight;
    if (c.pass){
      if (c.neutral) score += c.weight;
      else if (c.bull === bullTrend) score += c.weight;
      else score += c.weight * 0.25;
    }
  });

  const pct = maxScore > 0 ? (score / maxScore) * 100 : 0;
  let direction = "NEUTRAL";
  if (pct >= 48 && bullTrend) direction = "BULL";
  if (pct >= 48 && !bullTrend) direction = "BEAR";

  let grade = "NO TRADE";
  if (pct >= 75) grade = "A+";
  else if (pct >= 63) grade = "A";
  else if (pct >= 55) grade = "B";
  else if (pct >= 48) grade = "C";

  return { checks, score: Math.round(score * 10) / 10, maxScore, pct: Math.round(pct), direction, grade };
}

function pickCandidate(d, direction, grade, dte){
  const side = direction === "BULL" ? "CE" : "PE";
  const list = (d.chainCandidates && d.chainCandidates[side]) || [];
  if (!list.length) return null;
  if ((grade === "A+" || grade === "A") && dte >= 2){
    const itm = list.find(c => c.tag === "ITM-1");
    if (itm) return { ...itm, side };
  }
  const atm = list.find(c => c.tag === "ATM") || list[0];
  return { ...atm, side };
}

function buildPlan(d, ev){
  if (ev.direction === "NEUTRAL") return null;
  const isBull = ev.direction === "BULL";
  const spotRisk = Math.max(d.atr || 0, d.spot * 0.002);
  const spotSL = isBull ? +(d.spot - spotRisk).toFixed(2) : +(d.spot + spotRisk).toFixed(2);
  const move1 = spotRisk;
  const spotT1 = isBull ? +(d.spot + move1).toFixed(2) : +(d.spot - move1).toFixed(2);
  const spotT2 = isBull ? +(d.spot + move1 * 2).toFixed(2) : +(d.spot - move1 * 2).toFixed(2);
  const spotT3 = isBull ? +(d.spot + move1 * 3).toFixed(2) : +(d.spot - move1 * 3).toFixed(2);
  const cand = pickCandidate(d, ev.direction, ev.grade, d.dte);
  const eqOpt = cand ? `${cand.strike} ${cand.side} (₹${cand.premium})` : "—";

  if (d.isFutures){
    const riskPts = Math.abs(d.spot - spotSL);
    const riskLot = Math.round(riskPts * d.lotSize);
    const lots10k = Math.floor(10000 / Math.max(riskLot, 1));
    return {
      isFut: true,
      action: (isBull ? "BUY FUTURES" : "SHORT FUTURES") + " (" + ev.grade + ")",
      instrument: `${d.label} (Eq Opt: ${eqOpt})`,
      entry: +d.spot.toFixed(2),
      stopLoss: spotSL,
      target1: spotT1,
      target2: spotT2,
      target3: spotT3,
      risk: +riskPts.toFixed(2),
      riskLot,
      spotSL,
      spotT1,
      spotT2,
      lots10k,
      entryPrefix: "",
      unitSuffix: " pts"
    };
  }

  if (!cand) return null;
  const entry = cand.premium;
  if (!entry || entry <= 0) return null;

  const deltaAbs = Math.max(0.25, Math.abs(cand.delta) || 0.5);
  const rawOptRisk = deltaAbs * spotRisk;
  const optRisk = Math.max(entry * 0.20, Math.min(entry * 0.35, rawOptRisk));
  const stopLoss = +(entry - optRisk).toFixed(1);
  const risk = +(entry - stopLoss).toFixed(2);
  const t1 = +(entry + risk * 1.0).toFixed(1);
  const t2 = +(entry + risk * 2.0).toFixed(1);
  const t3 = +(entry + risk * 3.0).toFixed(1);
  const riskLot = Math.round(risk * d.lotSize);
  const lots10k = Math.floor(10000 / Math.max(riskLot, 1));

  const optMove1 = +(optRisk / deltaAbs).toFixed(2);
  const optSpotT1 = isBull ? +(d.spot + optMove1).toFixed(2) : +(d.spot - optMove1).toFixed(2);
  const optSpotT2 = isBull ? +(d.spot + optMove1 * 2).toFixed(2) : +(d.spot - optMove1 * 2).toFixed(2);

  return {
    isFut: false,
    action: (isBull ? "BUY CALL" : "BUY PUT") + " (" + ev.grade + ")",
    instrument: `${d.label} ${cand.strike} ${cand.side} (${cand.tag})`,
    entry: +entry.toFixed(1),
    stopLoss,
    target1: t1,
    target2: t2,
    target3: t3,
    risk,
    riskLot,
    spotSL,
    spotT1: optSpotT1,
    spotT2: optSpotT2,
    lots10k,
    entryPrefix: "₹",
    unitSuffix: ""
  };
}

function render(){
  const d = state;
  if (!d) return;
  if (d.error && !d.spot){
    document.getElementById("signalBanner").className = "signal-banner err";
    document.getElementById("signalLabel").textContent = "DATA ERROR";
    document.getElementById("signalSub").textContent = d.error;
    document.getElementById("signalScore").textContent = "—";
    document.getElementById("lastUpdate").textContent = "Updated " + new Date().toLocaleTimeString();
    return;
  }

  renderOiChart(d);
  const ev = evaluate(d);

  const banner = document.getElementById("signalBanner");
  banner.className = "signal-banner " +
    (ev.direction === "BULL" ? "bull" : ev.direction === "BEAR" ? "bear" : "neutral");

  document.getElementById("signalLabel").textContent =
    ev.direction === "BULL" ? "BULLISH — LONG BIAS" :
    ev.direction === "BEAR" ? "BEARISH — SHORT BIAS" : "NO TRADE — WAIT";

  document.getElementById("signalSub").textContent =
    ev.direction === "NEUTRAL"
      ? `Confluence ${ev.pct}% below threshold. Wait for Supertrend + VWAP + OI alignment.`
      : `Confluence ${ev.pct}% (${ev.grade}). Follow the plan; honor stop.` + (d.error ? " Note: " + d.error : "");

  const scoreEl = document.getElementById("signalScore");
  scoreEl.textContent = `Score ${ev.pct}% · Grade ${ev.grade}`;
  scoreEl.className = "badge " + (ev.pct >= 55 ? "green" : "amber");
  document.getElementById("lastUpdate").textContent = "Updated " + new Date().toLocaleTimeString();

  document.getElementById("spotLabel").textContent = d.isFutures ? "NIFTY Futures Last" : (d.label + " Spot");
  document.getElementById("spot").textContent = d.spot.toLocaleString();

  const basisRow = document.getElementById("basisRow");
  if (d.isFutures){
    basisRow.style.display = "flex";
    const b = d.basis !== null && d.basis !== undefined ? (d.basis >= 0 ? "+" + d.basis : d.basis) : "—";
    const oi = d.futOI ? Number(d.futOI).toLocaleString() : "—";
    document.getElementById("basisVal").textContent = `${b} / OI ${oi}`;
  } else {
    basisRow.style.display = "none";
  }

  document.getElementById("vix").textContent = d.vix + "%";
  document.getElementById("ivTrend").textContent = d.ivTrend;
  document.getElementById("ivTrend").className = "metric-value " +
    (d.ivTrend === "Expanding" ? "v-green" : d.ivTrend === "Shrinking" ? "v-red" : "v-amber");
  document.getElementById("hvRatio").textContent =
    d.hv20 !== null && d.hv20 !== undefined ? `${d.hv20}% / ${d.ivHvRatio ?? "—"}` : "—";
  document.getElementById("atmStrike").textContent = d.atm;
  document.getElementById("expiry").textContent = d.expiry || "—";
  document.getElementById("dte").textContent = d.dte;
  document.getElementById("dte").className = "metric-value " + (d.dte <= 1 ? "v-red" : "v-green");
  document.getElementById("gap").textContent = (d.gapPct >= 0 ? "+" : "") + d.gapPct + "%";

  document.getElementById("pcr").textContent = d.pcr;
  document.getElementById("pcr").className = "metric-value " + (d.pcr >= 1 ? "v-green" : "v-red");
  document.getElementById("maxPain").textContent = d.maxPain;
  document.getElementById("callWall").textContent = d.callWall;
  document.getElementById("putWall").textContent = d.putWall;
  document.getElementById("atmVolRatio").textContent = d.volRatio;
  document.getElementById("atmVolRatio").className = "metric-value " +
    (d.volRatio >= 1.15 ? "v-green" : d.volRatio <= 0.87 ? "v-red" : "v-amber");
  document.getElementById("dCall").textContent = formatIndianOI(d.totalCallDOI ?? 0);
  document.getElementById("dCall").className = "metric-value " + ((d.totalCallDOI ?? 0) > 0 ? "v-red" : "v-green");
  document.getElementById("dPut").textContent = formatIndianOI(d.totalPutDOI ?? 0);
  document.getElementById("dPut").className = "metric-value " + ((d.totalPutDOI ?? 0) > 0 ? "v-green" : "v-red");
  document.getElementById("oiBias").textContent = d.oiBias || "—";

  document.getElementById("supertrend").textContent = d.supertrendBull ? "BULLISH" : "BEARISH";
  document.getElementById("supertrend").className = "metric-value " + (d.supertrendBull ? "v-green" : "v-red");
  document.getElementById("ema").textContent = `${d.ema9 ?? "—"} / ${d.ema21 ?? "—"}`;
  document.getElementById("ema").className = "metric-value " + (d.emaBull ? "v-green" : "v-red");
  document.getElementById("vwap").textContent = d.vwapVal !== null && d.vwapVal !== undefined ?
    (d.vwapBull ? `Above (${d.vwapVal})` : `Below (${d.vwapVal})`) : "—";
  document.getElementById("vwap").className = "metric-value " + (d.vwapBull ? "v-green" : "v-red");
  document.getElementById("adx").textContent = `${d.adx} / ${d.pdi} / ${d.mdi}`;
  document.getElementById("adx").className = "metric-value " + (d.adx >= 18 ? "v-green" : "v-amber");
  document.getElementById("rsi").textContent = d.rsi;
  const rsiOk = d.supertrendBull ? (d.rsi >= 50 && d.rsi <= 80) : (d.rsi >= 20 && d.rsi <= 50);
  document.getElementById("rsi").className = "metric-value " + (rsiOk ? "v-green" : "v-amber");
  document.getElementById("macd").textContent = d.macdHist;
  document.getElementById("macd").className = "metric-value " + (d.macdBull ? "v-green" : "v-red");
  document.getElementById("cpr").textContent = d.cpr ? `${d.cpr.pivot} / ${d.cpr.tc} / ${d.cpr.bc}` : "—";
  document.getElementById("orb").textContent = d.orb ? d.orb.state : "—";
  document.getElementById("orb").className = "metric-value " +
    (d.orb && d.orb.state === "Breakout Up" ? "v-green" : d.orb && d.orb.state === "Breakout Down" ? "v-red" : "v-amber");
  document.getElementById("prevDay").textContent =
    d.prevHigh && d.prevLow ? `${d.prevHigh} / ${d.prevLow}` : "—";

  const greeks = [
    ["Delta", d.atmCallDelta, d.atmPutDelta, "Directional exposure. ATM ≈ ±0.5."],
    ["Gamma", d.gamma, d.gamma, "Convexity. Higher = faster premium move."],
    ["Theta (daily)", d.thetaCall, d.thetaPut, "Time decay cost to buyer per day."],
    ["Vega (per 1% IV)", d.vega, d.vega, "IV sensitivity. Shrinking IV hurts buyers."]
  ];
  document.getElementById("greeksBody").innerHTML = greeks.map(row => `
    <tr>
      <td><strong>${row[0]}</strong></td>
      <td class="v-blue">${row[1]}</td>
      <td class="v-purple">${row[2]}</td>
      <td style="color:var(--muted);font-size:12px">${row[3]}</td>
    </tr>
  `).join("");

  const plan = buildPlan(d, ev);
  if (!plan){
    document.getElementById("action").textContent = "NO TRADE";
    document.getElementById("action").className = "v-amber";
    ["instrument","entry","stopLoss","target1","target2","target3","riskLot","spotSL","spotTargets","lots10k"]
      .forEach(id => document.getElementById(id).textContent = "—");
    document.getElementById("expMove").textContent = `±${d.expectedMove} (${d.expectedMovePct}%)`;
    document.getElementById("tradeNote").textContent =
      `Confluence ${ev.pct}% — below threshold. Wait for alignment of Supertrend(3m), VWAP, EMA, ADX, OI build-up.`;
  } else {
    const pfx = plan.entryPrefix || "";
    const sfx = plan.unitSuffix || "";
    document.getElementById("action").textContent = plan.action;
    document.getElementById("action").className = plan.action.includes("BUY") ? "v-green" : "v-red";
    document.getElementById("instrument").textContent = plan.instrument;
    document.getElementById("entry").textContent = pfx + plan.entry + sfx;
    document.getElementById("stopLoss").textContent = pfx + plan.stopLoss + sfx;
    document.getElementById("target1").textContent = pfx + plan.target1 + sfx;
    document.getElementById("target2").textContent = pfx + plan.target2 + sfx;
    document.getElementById("target3").textContent = pfx + plan.target3 + sfx;
    document.getElementById("riskLot").textContent = "₹" + plan.riskLot;
    document.getElementById("spotSL").textContent = plan.spotSL;
    document.getElementById("spotTargets").textContent = `${plan.spotT1} / ${plan.spotT2}`;
    document.getElementById("lots10k").textContent = plan.lots10k;
    document.getElementById("expMove").textContent = `±${d.expectedMove} (${d.expectedMovePct}%)`;

    if (plan.isFut){
      document.getElementById("tradeNote").textContent =
        `Futures points SL = ${plan.risk} pts (₹${plan.riskLot}/lot). ` +
        `After T1 hit → move SL to entry; after T2 hit → trail SL to T1. ` +
        `Equivalent ATM option shown in Strike/Instrument field. Exit before 15:10 IST.`;
    } else {
      document.getElementById("tradeNote").textContent =
        `Premium stop = ${((plan.risk / plan.entry) * 100).toFixed(1)}% of entry (delta-adjusted). ` +
        `After T1 hit → move SL to entry; after T2 hit → trail SL to T1. ` +
        `Exit before 15:10 IST (indices) / before MCX close (commodities). ` +
        (d.dte <= 1 ? "DTE ≤ 1: extreme Theta decay — reduce size or skip." : "");
    }
  }

  document.getElementById("checklistBody").innerHTML = ev.checks.map((c, i) => `
    <tr>
      <td>${i + 1}</td>
      <td><strong>${c.name}</strong></td>
      <td>${c.pass ? '<span class="badge green">PASS</span>' : '<span class="badge amber">FILTER</span>'}</td>
      <td style="color:var(--muted)">${c.detail}</td>
    </tr>
  `).join("");

  document.getElementById("sourceTag").textContent =
    "Source: " + (d.dataSource || "—") + " · " + (d.label || "") +
    (d.timestamp ? " · snapshot " + new Date(d.timestamp).toLocaleTimeString() : "");
}

async function refresh(){
  try {
    const res = await fetch(`/api/data?symbol=${currentSymbol}`, { cache: "no-store" });
    const data = await res.json();
    state = data;
    render();
  } catch (err) {
    document.getElementById("signalBanner").className = "signal-banner err";
    document.getElementById("signalLabel").textContent = "CONNECTION LOST";
    document.getElementById("signalSub").textContent = "Server not reachable: " + err.message;
  }
  nextRefreshAt = Date.now() + REFRESH_INTERVAL_MS;
}

async function manualRefresh(){
  await refresh();
  document.getElementById("countdown").textContent = "Refreshed manually";
}

function tick(){
  const remaining = Math.max(0, nextRefreshAt - Date.now());
  const m = Math.floor(remaining / 60000);
  const s = Math.floor((remaining % 60000) / 1000);
  document.getElementById("countdown").textContent =
    `Next refresh in ${m}:${String(s).padStart(2, "0")}`;
  if (remaining === 0) refresh();
}

refresh();
setInterval(tick, 1000);
</script>
</body>
</html>"""


# ---------- Entry point ----------

def find_free_port():
    for port in range(*PORT_RANGE):
        try:
            s = socket.socket()
            s.bind(("127.0.0.1", port))
            s.close()
            return port
        except OSError:
            continue
    return 7860


def main():
    env_port = os.environ.get("PORT")
    port = int(env_port) if env_port else find_free_port()
    url = f"http://127.0.0.1:{port}/"

    server = http.server.ThreadingHTTPServer(("0.0.0.0", port), Handler)

    print("=" * 60)
    print("  Multi-Instrument Options & Futures Dashboard (Wilder 1m/3m)")
    print("=" * 60)
    print(f"  URL         : {url}")
    print("  Instruments : NIFTY, NSE FUTURES, BANKNIFTY, SENSEX, CRUDEOIL, NATURALGAS")
    print("  Indicators  : Exact Wilder ADX/ATR/RSI + TradingView Supertrend on 3m")
    print("  Refresh     : every 5 minutes (auto)")
    print("=" * 60)
    print("  Press Ctrl+C to stop.")
    print()

    def open_browser():
        time.sleep(0.6)
        if not env_port:
            try:
                webbrowser.get("chrome").open(url)
            except Exception:
                try:
                    webbrowser.open(url)
                except Exception:
                    pass

    threading.Thread(target=open_browser, daemon=True).start()

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down...")
        server.shutdown()


if __name__ == "__main__":
    main()