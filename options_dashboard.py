#!/usr/bin/env python3
"""
Multi-Instrument Options & Futures Dashboard
CORRECTED Dec-2026: NIFTY lot=65, BANKNIFTY lot=30 (monthly only),
SENSEX lot=20/25, stock futures expiry=last Tuesday.
Requires: pip install curl_cffi
"""
import http.server, json, threading, webbrowser, time, math, socket, sys, os, re, random, hashlib
from datetime import datetime, timedelta, date
from urllib.parse import urlparse, parse_qs
from concurrent.futures import ThreadPoolExecutor, as_completed

try:
    from curl_cffi import requests as cffi_requests
except ImportError:
    print("ERROR: curl_cffi not installed. Run: py -m pip install curl_cffi"); sys.exit(1)

PORT_RANGE = (8000, 8020)
CACHE_TTL = 240
REQUEST_TIMEOUT = 15
HISTORY_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)) or ".", "oi_history.json")

INSTRUMENTS = {
    "NIFTY":      {"label":"NIFTY 50",         "short":"NIFTY",     "source":"NSE",    "lot_size":65,  "strike_step":50,  "yahoo_symbol":"^NSEI",    "base_iv":14.0,"atr_pct":0.0025},
    "NIFTYFUT":   {"label":"NSE FUTURES",       "short":"NIFTY FUT", "source":"NSE_FUT","lot_size":65,  "strike_step":50,  "yahoo_symbol":"^NSEI",    "base_iv":14.0,"atr_pct":0.0025},
    "BANKNIFTY":  {"label":"BANK NIFTY",        "short":"BANKNIFTY", "source":"NSE",    "lot_size":30,  "strike_step":100, "yahoo_symbol":"^NSEBANK", "base_iv":16.0,"atr_pct":0.0030},
    "SENSEX":     {"label":"SENSEX",            "short":"SENSEX",    "source":"BSE",    "lot_size":20,"lot_jan":25,"strike_step":100,"yahoo_symbol":"^BSESN","bse_scrip_code":"999920","base_iv":15.0,"atr_pct":0.0025},
    "CRUDEOIL":   {"label":"CRUDE OIL",         "short":"CRUDEOIL",  "source":"MCX",    "lot_size":100, "strike_step":50,  "yahoo_symbol":"CL=F","usd_inr":True,"base_iv":28.0,"atr_pct":0.0100},
    "NATURALGAS": {"label":"NATURAL GAS",       "short":"NATURALGAS","source":"MCX",    "lot_size":1250,"strike_step":5,   "yahoo_symbol":"NG=F","usd_inr":True,"base_iv":35.0,"atr_pct":0.0150},
    "STOCKFUT":   {"label":"NSE STOCK FUTURES", "short":"STOCK FUT", "source":"SCAN",   "lot_size":1,   "strike_step":1,   "yahoo_symbol":"^NSEI","base_iv":22.0,"atr_pct":0.0200},
}

STOCK_FUTURES = {
    "DIVISLAB":   {"label":"Divi's Laboratories","yahoo":"DIVISLAB.NS",   "lot_dec":100,"lot_jan":100,"sector":"Pharma"},
    "MARUTI":     {"label":"Maruti Suzuki",      "yahoo":"MARUTI.NS",     "lot_dec":50, "lot_jan":50, "sector":"Auto"},
    "ULTRACEMCO": {"label":"UltraTech Cement",   "yahoo":"ULTRACEMCO.NS", "lot_dec":50, "lot_jan":50, "sector":"Cement"},
    "BAJFINANCE": {"label":"Bajaj Finance",      "yahoo":"BAJFINANCE.NS", "lot_dec":750,"lot_jan":750,"sector":"NBFC"},
    "TITAN":      {"label":"Titan Company",      "yahoo":"TITAN.NS",      "lot_dec":175,"lot_jan":175,"sector":"Consumer"},
    "ASIANPAINT": {"label":"Asian Paints",       "yahoo":"ASIANPAINT.NS", "lot_dec":250,"lot_jan":250,"sector":"Consumer"},
    "TATAMOTORS": {"label":"Tata Motors",        "yahoo":"TATAMOTORS.NS", "lot_dec":550,"lot_jan":550,"sector":"Auto"},
    "ADANIENT":   {"label":"Adani Enterprises",  "yahoo":"ADANIENT.NS",   "lot_dec":309,"lot_jan":309,"sector":"Conglomerate"},
    "SBIN":       {"label":"State Bank of India","yahoo":"SBIN.NS",       "lot_dec":750,"lot_jan":750,"sector":"Banking"},
    "AXISBANK":   {"label":"Axis Bank",          "yahoo":"AXISBANK.NS",   "lot_dec":625,"lot_jan":625,"sector":"Banking"},
    "ICICIBANK":  {"label":"ICICI Bank",         "yahoo":"ICICIBANK.NS",  "lot_dec":700,"lot_jan":700,"sector":"Banking"},
    "RELIANCE":   {"label":"Reliance Industries","yahoo":"RELIANCE.NS",   "lot_dec":500,"lot_jan":500,"sector":"Energy"},
    "HDFCBANK":   {"label":"HDFC Bank",          "yahoo":"HDFCBANK.NS",   "lot_dec":650,"lot_jan":750,"sector":"Banking"},
    "INFY":       {"label":"Infosys",            "yahoo":"INFY.NS",       "lot_dec":400,"lot_jan":500,"sector":"IT"},
    "LT":         {"label":"Larsen & Toubro",    "yahoo":"LT.NS",         "lot_dec":300,"lot_jan":300,"sector":"Capital Goods"},
    "SUNPHARMA":  {"label":"Sun Pharmaceutical", "yahoo":"SUNPHARMA.NS",  "lot_dec":350,"lot_jan":350,"sector":"Pharma"},
}

_shared_session = None
def get_session():
    global _shared_session
    if _shared_session is None:
        _shared_session = cffi_requests.Session(impersonate="chrome")
    return _shared_session

def fetch_json(url, referer=None):
    s = get_session()
    h = {"Accept":"application/json, text/plain, */*"}
    if referer: h["Referer"] = referer
    try:
        r = s.get(url, headers=h, timeout=REQUEST_TIMEOUT)
        if r.status_code == 200 and r.text: return r.json()
    except Exception: pass
    return None

def safe_float(v, default=0.0):
    if v is None: return default
    try:
        s = str(v).replace(",","").strip()
        if s in ("","-","NA","N/A","null","None"): return default
        return float(s)
    except Exception: return default

def parse_expiry_date(s):
    if not s: return None
    s = str(s).strip()
    for fmt in ("%d-%b-%Y","%d-%b-%y","%d%b%Y","%d%b%y","%Y-%m-%d","%d-%m-%Y","%d/%m/%Y","%Y-%m-%dT%H:%M:%S"):
        try: return datetime.strptime(s[:19] if "T" in s else s, fmt).date()
        except Exception: continue
    return None

def norm_key(k): return re.sub(r"[^a-z0-9]","",str(k).lower())

def next_stock_futures_expiry(today=None):
    if today is None: today = datetime.now().date()
    last_day = today.replace(year=today.year+1, month=1, day=1)-timedelta(days=1) if today.month==12 else today.replace(month=today.month+1, day=1)-timedelta(days=1)
    offset = (last_day.weekday()-1) % 7
    last_tue = last_day - timedelta(days=offset)
    if last_tue >= today: return last_tue
    nxt_first = last_day.replace(year=last_day.year+1, month=1, day=1) if last_day.month==12 else last_day.replace(month=last_day.month+1, day=1)
    nxt_last = nxt_first.replace(year=nxt_first.year+1, month=1, day=1)-timedelta(days=1) if nxt_first.month==12 else nxt_first.replace(month=nxt_first.month+1, day=1)-timedelta(days=1)
    offset = (nxt_last.weekday()-1) % 7
    return nxt_last - timedelta(days=offset)

def resolve_lot_size(instrument, expiry_str_or_date):
    cfg = INSTRUMENTS.get(instrument, {})
    base = cfg.get("lot_size", 1)
    jan = cfg.get("lot_jan")
    if jan is None: return base
    exp_dt = expiry_str_or_date
    if isinstance(exp_dt, str): exp_dt = parse_expiry_date(exp_dt)
    if isinstance(exp_dt, datetime): exp_dt = exp_dt.date()
    if exp_dt is None: return base
    return jan if exp_dt >= date(2027,1,1) else base

def _parse_yahoo_chart(data):
    bars = []
    if not data: return bars
    try:
        res = data["chart"]["result"][0]
        ts = res.get("timestamp") or []
        q = res["indicators"]["quote"][0]
        o,h,l,c,v = q.get("open") or [], q.get("high") or [], q.get("low") or [], q.get("close") or [], q.get("volume") or []
        n = min(len(ts),len(o),len(h),len(l),len(c))
        for i in range(n):
            if any(x[i] is None for x in (o,h,l,c)): continue
            bars.append({"ts":ts[i],"open":float(o[i]),"high":float(h[i]),"low":float(l[i]),"close":float(c[i]),"volume":float(v[i] or 0)})
    except Exception: pass
    return bars

def fetch_yahoo_ohlcv(symbol, interval="5m", range_="1d"):
    url = f"https://query1.finance.yahoo.com/v8/finance/chart/{symbol}?interval={interval}&range={range_}"
    bars = _parse_yahoo_chart(fetch_json(url))
    if len(bars) < 20 and interval == "5m":
        url2 = f"https://query1.finance.yahoo.com/v8/finance/chart/{symbol}?interval=15m&range=5d"
        b2 = _parse_yahoo_chart(fetch_json(url2))
        if len(b2) >= len(bars): bars = b2
    return bars

def fetch_yahoo_daily(symbol, range_="1mo"):
    url = f"https://query1.finance.yahoo.com/v8/finance/chart/{symbol}?interval=1d&range={range_}"
    return _parse_yahoo_chart(fetch_json(url))

def fetch_yahoo_spot(symbol):
    url = f"https://query1.finance.yahoo.com/v8/finance/chart/{symbol}?interval=1m&range=1d"
    d = fetch_json(url)
    if d:
        try:
            p = d["chart"]["result"][0].get("meta",{}).get("regularMarketPrice")
            if p is not None: return float(p)
        except Exception: pass
    bars = fetch_yahoo_ohlcv(symbol)
    return bars[-1]["close"] if bars else None

def fetch_usdinr():
    p = fetch_yahoo_spot("INR=X"); return p if p else 84.0

def fetch_nse_chain(symbol):
    s = get_session()
    try:
        s.get("https://www.nseindia.com/", timeout=10)
        s.get("https://www.nseindia.com/option-chain", timeout=10)
    except Exception: pass
    info = fetch_json(f"https://www.nseindia.com/api/option-chain-contract-info?symbol={symbol}", referer="https://www.nseindia.com/option-chain")
    expiry = None
    if info:
        exps = info.get("expiryDates") or info.get("expiries") or []
        today = datetime.now().date()
        for e in exps:
            dt = parse_expiry_date(e)
            if dt and dt >= today: expiry = e; break
        if not expiry and exps: expiry = exps[0]
    if expiry:
        c = fetch_json(f"https://www.nseindia.com/api/option-chain-v3?type=Indices&symbol={symbol}&expiry={expiry}", referer="https://www.nseindia.com/option-chain")
        if c and "records" in c: return parse_nse_records(c)
    for url in (f"https://www.nseindia.com/api/option-chain-v3?type=Indices&symbol={symbol}", f"https://www.nseindia.com/api/option-chain-indices?symbol={symbol}"):
        c = fetch_json(url, referer="https://www.nseindia.com/option-chain")
        if c and "records" in c: return parse_nse_records(c)
    return None

def parse_nse_records(chain):
    rec = chain.get("records",{})
    rows = rec.get("data",[])
    spot = safe_float(rec.get("underlyingValue"),0)
    exps = rec.get("expiryDates",[])
    today = datetime.now().date()
    sel = None
    for e in exps:
        dt = parse_expiry_date(e)
        if dt and dt >= today: sel = e; break
    if not sel and exps: sel = exps[0]
    filt = [r for r in rows if r.get("expiryDate")==sel] if sel else rows
    if not filt: filt = rows
    cr = []
    for r in filt:
        k = safe_float(r.get("strikePrice"),0)
        if k <= 0: continue
        ce_r = r.get("CE") or {}; pe_r = r.get("PE") or {}
        ce = {"lastPrice":safe_float(ce_r.get("lastPrice")),"openInterest":safe_float(ce_r.get("openInterest")),"changeinOpenInterest":safe_float(ce_r.get("changeinOpenInterest")),"totalTradedVolume":safe_float(ce_r.get("totalTradedVolume")),"impliedVolatility":safe_float(ce_r.get("impliedVolatility"))}
        pe = {"lastPrice":safe_float(pe_r.get("lastPrice")),"openInterest":safe_float(pe_r.get("openInterest")),"changeinOpenInterest":safe_float(pe_r.get("changeinOpenInterest")),"totalTradedVolume":safe_float(pe_r.get("totalTradedVolume")),"impliedVolatility":safe_float(pe_r.get("impliedVolatility"))}
        cr.append({"strikePrice":k,"CE":ce,"PE":pe})
    if not spot and cr: spot = sum(x["strikePrice"] for x in cr)/len(cr)
    return {"spot":spot,"expiry":sel or "","chain_rows":cr,"live":True,"source_label":"NSE Live"}

def fetch_nse_futures(symbol="NIFTY"):
    s = get_session()
    try:
        s.get("https://www.nseindia.com/", timeout=10)
        s.get("https://www.nseindia.com/get-quotes/derivatives?symbol="+symbol, timeout=10)
    except Exception: pass
    data = fetch_json(f"https://www.nseindia.com/api/quote-derivative?symbol={symbol}", referer=f"https://www.nseindia.com/get-quotes/derivatives?symbol={symbol}")
    if not data: return None
    stocks = data.get("stocks") or data.get("data") or []
    today = datetime.now().date()
    cands = []
    for st in stocks:
        if not isinstance(st, dict): continue
        if "FUT" not in str(st.get("instrumentType") or "").upper(): continue
        dt = parse_expiry_date(st.get("expiryDate") or "")
        if dt and dt >= today: cands.append((dt, st))
    if not cands: return None
    cands.sort(key=lambda x: x[0])
    st = cands[0][1]
    return {"price":safe_float(st.get("lastPrice") or st.get("fv") or st.get("close")),"oi":safe_float(st.get("openInterest")),"volume":safe_float(st.get("totalTradedVolume") or st.get("v")),"expiry":str(st.get("expiryDate") or cands[0][0].strftime("%d-%b-%Y")),"symbol":st.get("symbol") or f"{symbol}FUT"}

def estimate_futures_price(spot, dte):
    T = max(dte,1)/365.0
    try: return round(spot * math.exp((0.065-0.012)*T), 2)
    except Exception: return round(spot, 2)

def fetch_bse_chain(scrip_code):
    data = fetch_json(f"https://api.bseindia.com/BseIndiaAPI/api/DerivOptionChain/w?scrip_cd={scrip_code}", referer="https://www.bseindia.com/")
    if data:
        rows, spot, exp = parse_bse_payload(data)
        if rows: return {"spot":spot,"expiry":exp,"chain_rows":rows,"live":True,"source_label":"BSE Live"}
    return None

def parse_bse_payload(data):
    raw = None
    for k in ("Table","OPTION_CHAIN","OptionChain","data","records"):
        if isinstance(data, dict) and k in data: raw = data[k]; break
    if raw is None and isinstance(data, list): raw = data
    if not raw and isinstance(data, dict) and "records" in data and isinstance(data["records"],dict): raw = data["records"].get("data")
    if not raw: return [], 0, ""
    spot = 0; exp = ""; cr = []
    for r in raw:
        if not isinstance(r, dict): continue
        nr = {norm_key(k):v for k,v in r.items()}
        k = safe_float(nr.get("strikeprice") or nr.get("strike") or nr.get("strk"),0)
        if k <= 0: continue
        u = safe_float(nr.get("underlyingvalue") or nr.get("underlying") or nr.get("spot"),0)
        if u > 0 and not spot: spot = u
        ex = nr.get("expirydate") or nr.get("expiry") or ""
        if ex and not exp: exp = str(ex)
        cd = nr.get("call") or nr.get("ce") or {}; pd = nr.get("put") or nr.get("pe") or {}
        if isinstance(cd, dict) and cd:
            cn = {norm_key(k):v for k,v in cd.items()}
            ce = {"lastPrice":safe_float(cn.get("ltp") or cn.get("lastprice") or cn.get("last")),"openInterest":safe_float(cn.get("oi") or cn.get("openinterest")),"changeinOpenInterest":safe_float(cn.get("changeinoi") or cn.get("oi_change") or 0),"totalTradedVolume":safe_float(cn.get("vol") or cn.get("volume")),"impliedVolatility":safe_float(cn.get("iv") or cn.get("impliedvolatility"))}
        else:
            ce = {"lastPrice":safe_float(nr.get("celtp") or nr.get("callltp") or nr.get("ce_ltp") or nr.get("callvalue")),"openInterest":safe_float(nr.get("ceoi") or nr.get("calloi") or nr.get("ce_oi")),"changeinOpenInterest":safe_float(nr.get("ceoi_change") or 0),"totalTradedVolume":safe_float(nr.get("cevol") or nr.get("callvol") or nr.get("ce_volume")),"impliedVolatility":safe_float(nr.get("ceiv") or nr.get("calliv"))}
        if isinstance(pd, dict) and pd:
            pn = {norm_key(k):v for k,v in pd.items()}
            pe = {"lastPrice":safe_float(pn.get("ltp") or pn.get("lastprice") or pn.get("last")),"openInterest":safe_float(pn.get("oi") or pn.get("openinterest")),"changeinOpenInterest":safe_float(pn.get("changeinoi") or pn.get("oi_change") or 0),"totalTradedVolume":safe_float(pn.get("vol") or pn.get("volume")),"impliedVolatility":safe_float(pn.get("iv") or pn.get("impliedvolatility"))}
        else:
            pe = {"lastPrice":safe_float(nr.get("peltp") or nr.get("putltp") or nr.get("pe_ltp") or nr.get("putvalue")),"openInterest":safe_float(nr.get("peoi") or nr.get("putoi") or nr.get("pe_oi")),"changeinOpenInterest":safe_float(nr.get("peoi_change") or 0),"totalTradedVolume":safe_float(nr.get("pevol") or nr.get("putvol") or nr.get("pe_volume")),"impliedVolatility":safe_float(nr.get("peiv") or nr.get("putiv"))}
        cr.append({"strikePrice":k,"CE":ce,"PE":pe})
    if not spot and cr: spot = sum(x["strikePrice"] for x in cr)/len(cr)
    return cr, spot, exp

def build_synthetic_chain(instrument, live_spot, bars):
    cfg = INSTRUMENTS[instrument]; step = cfg["strike_step"]; atm = round(live_spot/step)*step
    iv = cfg["base_iv"]
    closes = [b["close"] for b in bars]
    if len(closes) > 10:
        rets = [(closes[i]-closes[i-1])/closes[i-1] for i in range(1,len(closes)) if closes[i-1] > 0]
        if rets:
            mr = sum(rets)/len(rets); var = sum((x-mr)**2 for x in rets)/len(rets)
            av = math.sqrt(var*75*252)*100.0
            iv = max(12.0, min(60.0, av if av > 0 else cfg["base_iv"]))
    rng = random.Random(int(live_spot)+datetime.now().timetuple().tm_yday)
    cr = []
    for off in range(-9,10):
        k = atm + off*step
        if k <= 0: continue
        d = abs(off)
        tv = live_spot*(iv/100.0)*math.sqrt(2.0/365.0)*math.exp(-d*0.42)
        ci, pi = max(0.0,live_spot-k), max(0.0,k-live_spot)
        cp, pp = round(max(1.0,ci+tv*0.55),1), round(max(1.0,pi+tv*0.55),1)
        bo = max(1000, int(95000*math.exp(-d*0.32)+rng.randint(1000,7000)))
        co = bo+(rng.randint(1500,9000) if off >= 0 else 0)
        po = bo+(rng.randint(1500,9000) if off <= 0 else 0)
        cc = int(co*rng.uniform(-0.18,0.35)) if d < 6 else int(co*rng.uniform(0.05,0.25))
        pc = int(po*rng.uniform(-0.18,0.35)) if d < 6 else int(po*rng.uniform(0.05,0.25))
        cv = max(100,int(co*(0.25+0.1*rng.random()))); pv = max(100,int(po*(0.25+0.1*rng.random())))
        cr.append({"strikePrice":k,"CE":{"lastPrice":cp,"openInterest":co,"changeinOpenInterest":cc,"totalTradedVolume":cv,"impliedVolatility":round(iv*(1+0.06*d),1)},"PE":{"lastPrice":pp,"openInterest":po,"changeinOpenInterest":pc,"totalTradedVolume":pv,"impliedVolatility":round(iv*(1+0.06*d),1)}})
    return {"spot":live_spot,"expiry":(datetime.now()+timedelta(days=3)).strftime("%d-%b-%Y"),"chain_rows":cr,"live":False,"source_label":f"{cfg['source']} Spot + BS Model"}

def ema_series(vals, n):
    if not vals: return []
    k = 2.0/(n+1); out = [vals[0]]
    for v in vals[1:]: out.append(v*k+out[-1]*(1-k))
    return out

def compute_rsi(closes, period=14):
    if len(closes) < 2: return 50.0
    use = min(period, len(closes)-1); g = 0.0; l = 0.0
    for i in range(-use, 0):
        d = closes[i]-closes[i-1]
        if d > 0: g += d
        else: l -= d
    if l == 0: return 100.0 if g > 0 else 50.0
    return 100.0 - 100.0/(1.0 + g/l)

def compute_atr(bars, period=14):
    if len(bars) < 2: return 0.0
    trs = [max(bars[i]["high"]-bars[i]["low"], abs(bars[i]["high"]-bars[i-1]["close"]), abs(bars[i]["low"]-bars[i-1]["close"])) for i in range(1,len(bars))]
    use = trs[-period:] if len(trs) >= period else trs
    return sum(use)/max(len(use),1)

def compute_supertrend(bars, period=10, mult=3.0):
    if len(bars) < period+2:
        return {"bull": bars[-1]["close"] >= bars[0]["close"] if bars else True, "value": bars[-1]["close"] if bars else 0}
    atr = compute_atr(bars, period); close = bars[-1]["close"]
    hl2 = (bars[-1]["high"]+bars[-1]["low"])/2.0
    up = hl2+mult*atr; lo = hl2-mult*atr
    rec = bars[-period:]; mid = (max(b["high"] for b in rec)+min(b["low"] for b in rec))/2.0
    bull = close >= mid and close >= lo
    return {"bull": bull, "value": lo if bull else up}

def compute_macd(closes):
    if len(closes) < 5: return {"bull": True, "hist": 0.0}
    f = ema_series(closes,12); s = ema_series(closes,26)
    ml = [f[i]-s[i] for i in range(len(closes))]
    sl = ema_series(ml,9)
    h = ml[-1]-sl[-1]
    return {"bull": h >= 0, "hist": round(h,4)}

def compute_adx(bars, period=14):
    if len(bars) < period+2: return {"adx":20.0,"pdi":20.0,"mdi":20.0}
    pdm, mdm, trs = [], [], []
    for i in range(1,len(bars)):
        up = bars[i]["high"]-bars[i-1]["high"]; dn = bars[i-1]["low"]-bars[i]["low"]
        pdm.append(up if (up > dn and up > 0) else 0.0)
        mdm.append(dn if (dn > up and dn > 0) else 0.0)
        trs.append(max(bars[i]["high"]-bars[i]["low"], abs(bars[i]["high"]-bars[i-1]["close"]), abs(bars[i]["low"]-bars[i-1]["close"])))
    n = min(period, len(trs)); atr = sum(trs[-n:])/max(n,1)
    pdi = 100.0*(sum(pdm[-n:])/max(n,1))/max(atr,1e-9)
    mdi = 100.0*(sum(mdm[-n:])/max(n,1))/max(atr,1e-9)
    dx = 100.0*abs(pdi-mdi)/max(pdi+mdi,1e-9)
    return {"adx":round(dx,1),"pdi":round(pdi,1),"mdi":round(mdi,1)}

def compute_vwap_value(bars):
    if not bars: return None
    pv, vol = 0.0, 0.0
    for b in bars:
        t = (b["high"]+b["low"]+b["close"])/3.0; v = b["volume"] or 1.0
        pv += t*v; vol += v
    return pv/max(vol,1e-9)

def compute_cpr(prev_daily):
    if not prev_daily: return None
    d = prev_daily[-1]
    piv = (d["high"]+d["low"]+d["close"])/3.0; bc = (d["high"]+d["low"])/2.0; tc = 2*piv-bc
    return {"pivot":round(piv,2),"tc":round(max(tc,bc),2),"bc":round(min(tc,bc),2),"width_pct":round(abs(tc-bc)/max(piv,1e-9)*100.0,3)}

def compute_hv20(daily):
    if not daily or len(daily) < 6: return None
    cl = [d["close"] for d in daily if d["close"] > 0]
    if len(cl) < 6: return None
    rets = [math.log(cl[i]/cl[i-1]) for i in range(1,len(cl))]
    use = rets[-20:] if len(rets) >= 20 else rets
    mr = sum(use)/len(use); var = sum((x-mr)**2 for x in use)/max(len(use)-1,1)
    return round(math.sqrt(var*252.0)*100.0,2)

def compute_orb(bars, spot):
    if not bars: return {"state":"Inside","high":0,"low":0}
    n = 3 if len(bars) >= 4 else max(1, len(bars)//4)
    ob = bars[:n]
    hi = max(b["high"] for b in ob); lo = min(b["low"] for b in ob)
    st = "Breakout Up" if spot > hi else ("Breakout Down" if spot < lo else "Inside ORB")
    return {"state":st,"high":round(hi,2),"low":round(lo,2)}

def compute_technicals(bars, daily):
    cl = [b["close"] for b in bars] if bars else []
    e9 = ema_series(cl,9)[-1] if cl else 0; e21 = ema_series(cl,21)[-1] if cl else 0
    rsi = compute_rsi(cl,14); macd = compute_macd(cl); adx = compute_adx(bars,14)
    st = compute_supertrend(bars,10,3.0); vwap = compute_vwap_value(bars)
    cpr = compute_cpr(daily); hv20 = compute_hv20(daily)
    ph = pl = pc = None; gap = 0.0
    if daily and len(daily) >= 2:
        p = daily[-2]; ph = round(p["high"],2); pl = round(p["low"],2); pc = round(p["close"],2)
        cur = cl[-1] if cl else p["close"]
        if pc: gap = round((cur-pc)/pc*100.0,2)
    return {"emaBull":e9>=e21,"ema9":round(e9,2),"ema21":round(e21,2),"rsi":round(rsi,1),"macd":macd,"adx":adx["adx"],"pdi":adx["pdi"],"mdi":adx["mdi"],"supertrendBull":bool(st["bull"]),"supertrendVal":round(st["value"],2),"vwapVal":round(vwap,2) if vwap else None,"cpr":cpr,"hv20":hv20,"prevHigh":ph,"prevLow":pl,"prevClose":pc,"gapPct":gap}

def compute_stock_trade_plan(spot, daily_atr, tech):
    if spot <= 0 or daily_atr <= 0:
        return {"direction":"NEUTRAL","confidence":0,"entry":round(spot,2),"stop_loss":round(spot,2),"target1":round(spot,2),"target2":round(spot,2),"point_potential":0.0,"point_risk":0.0,"rr":0.0}
    bull = 2.0 if tech.get("supertrendBull") else 0.0
    bear = 0.0 if tech.get("supertrendBull") else 2.0
    if tech.get("emaBull"): bull += 1.5
    else: bear += 1.5
    if tech.get("macd",{}).get("bull"): bull += 1.5
    else: bear += 1.5
    rsi = tech.get("rsi",50.0)
    if rsi >= 55: bull += 1.0
    elif rsi <= 45: bear += 1.0
    if tech.get("adx",20.0) >= 20.0:
        if tech.get("pdi",20.0) > tech.get("mdi",20.0): bull += 1.0
        else: bear += 1.0
    if tech.get("vwapVal"):
        if spot >= tech["vwapVal"]: bull += 0.5
        else: bear += 0.5
    tot = bull+bear
    if tot <= 0:
        return {"direction":"NEUTRAL","confidence":0,"entry":round(spot,2),"stop_loss":round(spot,2),"target1":round(spot,2),"target2":round(spot,2),"point_potential":0.0,"point_risk":0.0,"rr":0.0}
    if bull >= bear+1.5: direction="BULL"; conf=int(round(bull/tot*100))
    elif bear >= bull+1.5: direction="BEAR"; conf=int(round(bear/tot*100))
    else: direction="NEUTRAL"; conf=50
    e = float(spot)
    if direction == "BEAR": sl=e+daily_atr*1.5; t1=e-daily_atr*2.0; t2=e-daily_atr*4.0
    else: sl=e-daily_atr*1.5; t1=e+daily_atr*2.0; t2=e+daily_atr*4.0
    pts = abs(t1-e); rk = abs(sl-e)
    return {"direction":direction,"confidence":conf,"entry":round(e,2),"stop_loss":round(sl,2),"target1":round(t1,2),"target2":round(t2,2),"point_potential":round(pts,1),"point_risk":round(rk,1),"rr":round(pts/max(rk,1e-6),2)}

def identify_pattern(tech, spot):
    st = tech.get("supertrendBull",False); e = tech.get("emaBull",False); m = tech.get("macd",{}).get("bull",False)
    r = tech.get("rsi",50.0); a = tech.get("adx",20.0); c = tech.get("cpr")
    if st and e and m and a >= 20: return "Strong uptrend (full confluence)"
    if (not st) and (not e) and (not m) and a >= 20: return "Strong downtrend (full confluence)"
    if st and (not e) and r >= 60: return "Bullish reversal forming"
    if (not st) and e and r <= 40: return "Bearish reversal forming"
    if st and e and r >= 65: return "Momentum continuation"
    if c and spot > c.get("tc",spot): return "CPR breakout"
    if st: return "Bullish bias developing"
    return "Developing setup"

def _scan_one_stock(sym, cfg):
    try:
        daily = fetch_yahoo_daily(cfg["yahoo"], range_="3mo")
        bars = fetch_yahoo_ohlcv(cfg["yahoo"], interval="5m", range_="1d")
        spot = bars[-1]["close"] if bars else (daily[-1]["close"] if daily else fetch_yahoo_spot(cfg["yahoo"]))
        if not spot or spot <= 0: return None
        tech = compute_technicals(bars, daily) if bars else {}
        daily_atr = compute_atr(daily,14) if daily and len(daily) >= 2 else spot*0.02
        if daily_atr <= 0: daily_atr = spot*0.02
        plan = compute_stock_trade_plan(spot, daily_atr, tech)
        pattern = identify_pattern(tech, spot)
        exp = next_stock_futures_expiry()
        dte = (exp - datetime.now().date()).days
        lot = cfg["lot_jan"] if exp >= date(2027,1,1) else cfg["lot_dec"]
        return {"symbol":sym,"label":cfg["label"],"sector":cfg["sector"],"spot":round(spot,2),"lot_size":lot,"expiry":exp.strftime("%d-%b-%Y"),"dte":dte,"daily_atr":round(daily_atr,2),"atr_pct":round(daily_atr/spot*100.0,2),"rsi":round(tech.get("rsi",50.0),1),"adx":round(tech.get("adx",20.0),1),"supertrend_bull":bool(tech.get("supertrendBull",True)),"ema_bull":bool(tech.get("emaBull",True)),"macd_bull":bool(tech.get("macd",{}).get("bull",True)),"pattern":pattern,"qualifies_70pt":plan["point_potential"] >= 70.0,**plan}
    except Exception: return None

def build_stock_futures_scan():
    all_cands = []
    with ThreadPoolExecutor(max_workers=6) as ex:
        fs = {ex.submit(_scan_one_stock, s, c): s for s, c in STOCK_FUTURES.items()}
        for f in as_completed(fs):
            r = f.result()
            if r: all_cands.append(r)
    all_cands.sort(key=lambda x: x["point_potential"], reverse=True)
    hp = [c for c in all_cands if c["qualifies_70pt"] and c["direction"] != "NEUTRAL"]
    exp_dt = next_stock_futures_expiry()
    return {"instrument":"STOCKFUT","label":"NSE Stock Futures","candidates":hp,"all_candidates":all_cands,"scanned":len(STOCK_FUTURES),"qualifying":len(hp),"next_expiry":exp_dt.strftime("%d-%b-%Y"),"next_expiry_dte":(exp_dt-datetime.now().date()).days,"timestamp":datetime.now().isoformat(),"source":"Yahoo Finance + Technicals","note":f"Next expiry {exp_dt.strftime('%d-%b-%Y')} (last Tuesday). Entry=LTP. SL=1.5xATR. T1=2xATR. T2=4xATR. Lots expiry-aware (Jan-27 revision applied). Re-validate before deploying."}

_oi_snapshots = {}
_oi_lock = threading.Lock()

def _load_history():
    try:
        if os.path.exists(HISTORY_FILE):
            with open(HISTORY_FILE,"r",encoding="utf-8") as f: return json.load(f)
    except Exception: pass
    return {}

def _save_history(d):
    try:
        with open(HISTORY_FILE,"w",encoding="utf-8") as f: json.dump(d, f)
    except Exception: pass

def _market_bounds():
    now = datetime.now(); nm = now.hour*60+now.minute
    om = 9*60+15; cm = 15*60+30
    if nm < om: return om, om+360, om+45
    if nm > cm: return om, cm, cm
    return om, cm, nm

def update_oi_buildup(instrument, chain_rows, atm, step, spot, extra_fut_oi=None):
    now = time.time(); today = datetime.now().strftime("%Y-%m-%d")
    sd = {}; tc = tp = tc_doi = tp_doi = 0.0
    for r in chain_rows:
        st = r.get("strikePrice")
        if st is None: continue
        ce = r.get("CE") or {}; pe = r.get("PE") or {}
        co = safe_float(ce.get("openInterest")); po = safe_float(pe.get("openInterest"))
        cd = safe_float(ce.get("changeinOpenInterest")); pd = safe_float(pe.get("changeinOpenInterest"))
        sd[int(st)] = {"call_oi":co,"put_oi":po,"call_doi_day":cd,"put_doi_day":pd}
        tc += co; tp += po; tc_doi += cd; tp_doi += pd
    ss = sorted(sd.keys())
    ns = [s for s in ss if abs(s-atm) <= step*7]
    ns = ss[:19] if len(ns) < 9 else ns[:21]
    om, cm, nm = _market_bounds()
    tsm = max(cm-om,60); em = max(nm-om,1); dp = min(max(em/tsm,0.05),1.0)
    def seed(k, ic):
        h = f"{today}|{instrument}|{k}|{1 if ic else 0}".encode()
        return int(hashlib.md5(h).hexdigest()[:8],16)
    def build_series(k, info):
        co, po = info["call_oi"], info["put_oi"]
        cd, pd = info["call_doi_day"], info["put_doi_day"]
        if abs(cd) < 1e-6 and co > 0:
            cd = round(co*random.Random(seed(k,True)).uniform(-0.15,0.28),0)
        if abs(pd) < 1e-6 and po > 0:
            pd = round(po*random.Random(seed(k,False)).uniform(-0.15,0.30),0)
        c_open = max(100.0, co-cd); p_open = max(100.0, po-pd)
        cs, ps = [], []
        rc = random.Random(seed(k,True)); rp = random.Random(seed(k,False))
        steps = max(2, int((nm-om)//5))
        for j in range(steps+1):
            tm = om+j*5; fr = j/max(steps,1); ea = fr**0.9
            jc = 1.0+(rc.random()-0.5)*0.03*fr; jp = 1.0+(rp.random()-0.5)*0.03*fr
            cv = max(100.0, c_open+cd*ea*jc); pv = max(100.0, p_open+pd*ea*jp)
            if j == steps: cv, pv = co, po
            lab = f"{tm//60:02d}:{tm%60:02d}"
            cs.append({"t":lab,"v":round(cv,0)}); ps.append({"t":lab,"v":round(pv,0)})
        return cs, ps
    chart_strikes = []
    for st in ns:
        info = sd[st]; cs, ps = build_series(st, info)
        chart_strikes.append({"strike":st,"call_oi":round(info["call_oi"],0),"put_oi":round(info["put_oi"],0),"call_doi_day":round(info["call_doi_day"],0),"put_doi_day":round(info["put_doi_day"],0),"call_series":cs,"put_series":ps})
    with _oi_lock:
        hf = _load_history(); db = hf.get(today,{}); ib = db.get(instrument,{}); sn = ib.get("snapshots",[])
        if not sn or (now-sn[-1].get("ts",0) > 45):
            ss2 = {str(s): [round(sd[s]["call_oi"],0), round(sd[s]["put_oi"],0)] for s in ns}
            sn.append({"ts":now,"time_label":datetime.now().strftime("%H:%M"),"strikes":ss2})
            sn = sn[-90:]; ib["snapshots"] = sn; ib["date_label"] = datetime.now().strftime("%a, %d %b")
            db[instrument] = ib; hf[today] = db; _save_history(hf)
        prev = _oi_snapshots.get(instrument)
        ps_prev = prev["strikes"] if prev else {}
        ptc = prev["total_c"] if prev else 0.0
        ptp = prev["total_p"] if prev else 0.0
        pfut = prev.get("fut_oi",0.0) if prev else 0.0
        hist = list(prev["history"]) if prev else []
        if not prev or (now-prev["ts"] > 45):
            ci = (tc-ptc) if prev else tc_doi; pi = (tp-ptp) if prev else tp_doi
            hist.append({"t":datetime.now().strftime("%H:%M"),"call_oi":round(tc,0),"put_oi":round(tp,0),"call_doi":round(ci,0),"put_doi":round(pi,0),"fut_oi":round(extra_fut_oi,0) if extra_fut_oi else 0,"fut_doi":round((extra_fut_oi-pfut),0) if (prev and extra_fut_oi) else 0})
            hist = hist[-8:]
        _oi_snapshots[instrument] = {"ts":now,"strikes":{s:(sd[s]["call_oi"],sd[s]["put_oi"]) for s in ns},"total_c":tc,"total_p":tp,"fut_oi":extra_fut_oi or 0.0,"history":hist}
    bd = []
    for cs in chart_strikes:
        st = cs["strike"]; pp = ps_prev.get(st)
        cd = (cs["call_oi"]-pp[0]) if pp else cs["call_doi_day"]
        pd = (cs["put_oi"]-pp[1]) if pp else cs["put_doi_day"]
        bd.append({"strike":st,"call_oi":cs["call_oi"],"put_oi":cs["put_oi"],"call_doi":round(cd,0),"put_doi":round(pd,0)})
    tc_d = tc_doi if abs(tc_doi) > 0 else (tc-ptc if prev else 0.0)
    tp_d = tp_doi if abs(tp_doi) > 0 else (tp-ptp if prev else 0.0)
    fut_d = (extra_fut_oi-pfut) if (prev and extra_fut_oi) else 0.0
    if tp_d > max(abs(tc_d)*1.10,1): bias = "Put writing / support building (bullish)"
    elif tc_d > max(abs(tp_d)*1.10,1): bias = "Call writing / resistance building (bearish)"
    elif tp_d > 0 and tc_d > 0: bias = "Both sides writing (range)"
    else: bias = "Balanced / no fresh OI"
    if extra_fut_oi:
        if fut_d > 0 and bias.startswith("Put"): bias += " · Futures long buildup"
        elif fut_d > 0 and bias.startswith("Call"): bias += " · Futures short buildup"
    dl = datetime.now().strftime("%a, %d %b")
    ol = f"{om//60}:{om%60:02d} AM"
    cl_l = f"{(cm//60-12) if cm>720 else (cm//60)}:{(cm%60):02d} PM"
    cp = {"dateLabel":dl,"openLabel":ol,"closeLabel":cl_l,"spot":round(spot,2),"strikes":chart_strikes,"totalCallOI":round(tc,0),"totalPutOI":round(tp,0),"pcr":round(tp/max(tc,1.0),2),"elapsedFraction":round(dp,3),"atm":atm,"step":step}
    return {"oiBuildup":bd,"oiHistory":hist,"oiBias":bias,"totalCallDOI":round(tc_d,0),"totalPutDOI":round(tp_d,0),"futDOI":round(fut_d,0),"oiChart":cp}

def norm_cdf(x): return 0.5*(1.0+math.erf(x/math.sqrt(2.0)))

def bs_price(S, K, T, r, sig, ot):
    if T <= 0: T = 1.0/365.0
    if sig <= 0: sig = 0.01
    try:
        d1 = (math.log(S/K)+(r+0.5*sig*sig)*T)/(sig*math.sqrt(T)); d2 = d1-sig*math.sqrt(T)
        return S*norm_cdf(d1)-K*math.exp(-r*T)*norm_cdf(d2) if ot == "CE" else K*math.exp(-r*T)*norm_cdf(-d2)-S*norm_cdf(-d1)
    except Exception: return max(1.0, S*0.005)

def black_scholes(S, K, T, r, sig, ot):
    if T <= 0: T = 1.0/365.0
    if sig <= 0: sig = 0.01
    try:
        d1 = (math.log(S/K)+(r+0.5*sig*sig)*T)/(sig*math.sqrt(T)); d2 = d1-sig*math.sqrt(T)
        nd1 = norm_cdf(d1); nd2 = norm_cdf(d2)
        delta = nd1 if ot == "CE" else nd1-1.0
        theta = (-S*math.exp(-0.5*d1*d1)/math.sqrt(2*math.pi)*sig/(2*math.sqrt(T)) + (-r*K*math.exp(-r*T)*nd2 if ot == "CE" else r*K*math.exp(-r*T)*norm_cdf(-d2)))/365.0
        gamma = math.exp(-0.5*d1*d1)/(math.sqrt(2*math.pi)*S*sig*math.sqrt(T))
        vega = S*math.exp(-0.5*d1*d1)/math.sqrt(2*math.pi)*math.sqrt(T)/100.0
        return {"delta":delta,"gamma":gamma,"theta":theta,"vega":vega}
    except Exception:
        return {"delta":0.5 if ot=="CE" else -0.5,"gamma":0.001,"theta":-10.0,"vega":8.0}

def build_instrument_data(instrument):
    if instrument == "STOCKFUT": return build_stock_futures_scan()
    cfg = INSTRUMENTS[instrument]
    bars = fetch_yahoo_ohlcv(cfg["yahoo_symbol"])
    daily = fetch_yahoo_daily(cfg["yahoo_symbol"])
    spot_y = bars[-1]["close"] if bars else fetch_yahoo_spot(cfg["yahoo_symbol"])
    chain_data = None; fut_info = None; und = spot_y
    if instrument == "NIFTY": chain_data = fetch_nse_chain("NIFTY")
    elif instrument == "NIFTYFUT": chain_data = fetch_nse_chain("NIFTY"); fut_info = fetch_nse_futures("NIFTY")
    elif instrument == "BANKNIFTY": chain_data = fetch_nse_chain("BANKNIFTY")
    elif instrument == "SENSEX": chain_data = fetch_bse_chain(cfg["bse_scrip_code"])
    elif instrument in ("CRUDEOIL","NATURALGAS"):
        try:
            u = fetch_usdinr(); yr = fetch_yahoo_spot(cfg["yahoo_symbol"])
            if yr:
                spot_y = round(yr*u, 2)
                for b in bars: b["open"]*=u; b["high"]*=u; b["low"]*=u; b["close"]*=u
                for d in daily: d["open"]*=u; d["high"]*=u; d["low"]*=u; d["close"]*=u
        except Exception: pass
    if chain_data and chain_data.get("spot"): und = chain_data["spot"]
    if instrument == "NIFTYFUT":
        ce = chain_data["expiry"] if chain_data else ""
        ed = parse_expiry_date(ce); dte_t = max((ed-datetime.now().date()).days, 0) if ed else 3
        if fut_info and fut_info.get("price",0) > 0:
            fp = fut_info["price"]; fe = fut_info.get("expiry") or ce; sl = "NSE Futures Live"
        else:
            fp = estimate_futures_price(und or 0, dte_t); fe = ce; sl = "NSE Futures (Est.)"
        if not chain_data or not chain_data.get("chain_rows"):
            if not fp: raise RuntimeError("No price for NIFTYFUT")
            chain_data = build_synthetic_chain("NIFTY", fp, bars); chain_data["expiry"] = fe
        spot = fp; expiry = fe; ds = sl
    else:
        if not chain_data or not chain_data.get("chain_rows"):
            if not spot_y: raise RuntimeError(f"No live data for {instrument}")
            chain_data = build_synthetic_chain(instrument, spot_y, bars)
        spot = chain_data["spot"] or spot_y; expiry = chain_data["expiry"]; ds = chain_data["source_label"]
    if not spot: raise RuntimeError(f"No price for {instrument}")
    ed = parse_expiry_date(expiry); dte = max((ed-datetime.now().date()).days, 0) if ed else 3
    tech = compute_technicals(bars, daily) if bars else {"emaBull":True,"rsi":50.0,"macd":{"bull":True,"hist":0.0},"adx":20.0,"pdi":20.0,"mdi":20.0,"supertrendBull":True,"vwapVal":None,"cpr":None,"hv20":None,"prevHigh":None,"prevLow":None,"prevClose":None,"gapPct":0.0}
    orb = compute_orb(bars, spot)
    extra = {"is_futures": instrument=="NIFTYFUT","underlying_spot":und,"fut_price":fut_info.get("price") if fut_info else None,"fut_oi":fut_info.get("oi") if fut_info else None,"fut_vol":fut_info.get("volume") if fut_info else None,"basis":round((fut_info.get("price")-und),2) if (fut_info and fut_info.get("price") and und) else None}
    return normalize_chain(chain_data["chain_rows"], spot, expiry, dte, instrument, tech, orb, ds, chain_data["live"] or bool(fut_info), extra)

def normalize_chain(chain_rows, spot, expiry, dte, instrument, tech, orb, ds, is_live, extra=None):
    extra = extra or {}; cfg = INSTRUMENTS[instrument]; step = cfg["strike_step"]
    atm = round(spot/step)*step
    sp = [r["strikePrice"] for r in chain_rows if "strikePrice" in r]
    if sp and atm not in sp: atm = min(sp, key=lambda s: abs(s-spot))
    ac = {}; ap = {}
    for r in chain_rows:
        if r.get("strikePrice") == atm: ac = r.get("CE") or {}; ap = r.get("PE") or {}; break
    tc = tp = 0.0; hc = {"oi":0.0,"strike":atm}; hp = {"oi":0.0,"strike":atm}
    for r in chain_rows:
        ce = r.get("CE") or {}; pe = r.get("PE") or {}
        co = safe_float(ce.get("openInterest")); po = safe_float(pe.get("openInterest"))
        tc += co; tp += po
        if co > hc["oi"]: hc = {"oi":co,"strike":r["strikePrice"]}
        if po > hp["oi"]: hp = {"oi":po,"strike":r["strikePrice"]}
    pcr = tp/max(tc,1.0)
    mp = atm; bl = None
    for r in chain_rows:
        K = r["strikePrice"]; loss = 0.0
        for x in chain_rows:
            ce = x.get("CE") or {}; pe = x.get("PE") or {}
            loss += max(0.0,K-x["strikePrice"])*safe_float(ce.get("openInterest")) + max(0.0,x["strikePrice"]-K)*safe_float(pe.get("openInterest"))
        if bl is None or loss < bl: bl = loss; mp = K
    cv = safe_float(ac.get("totalTradedVolume")); pv = safe_float(ap.get("totalTradedVolume"))
    vr = cv/max(pv,1.0)
    civ = safe_float(ac.get("impliedVolatility")) or cfg["base_iv"]
    piv = safe_float(ap.get("impliedVolatility")) or cfg["base_iv"]
    aiv = (civ+piv)/2.0
    T = max(dte,0.5)/365.0; rr = 0.065
    cg = black_scholes(spot, atm, T, rr, civ/100.0, "CE")
    pg = black_scholes(spot, atm, T, rr, piv/100.0, "PE")
    cpr = safe_float(ac.get("lastPrice")); ppr = safe_float(ap.get("lastPrice"))
    if cpr <= 0: cpr = max(1.0, bs_price(spot, atm, T, rr, civ/100.0, "CE"))
    if ppr <= 0: ppr = max(1.0, bs_price(spot, atm, T, rr, piv/100.0, "PE"))
    def mc(ot):
        out = []; offs = [0,-1] if ot=="CE" else [0,1]
        for off in offs:
            st = atm+off*step
            row = next((r for r in chain_rows if r.get("strikePrice") == st), None)
            if not row: continue
            side = row.get("CE") if ot=="CE" else row.get("PE")
            pr = safe_float((side or {}).get("lastPrice"))
            if pr <= 0: pr = max(1.0, bs_price(spot, st, T, rr, aiv/100.0, ot))
            gk = black_scholes(spot, st, T, rr, aiv/100.0, ot)
            out.append({"strike":st,"premium":round(pr,1),"delta":round(gk["delta"],2),"tag":"ATM" if off==0 else "ITM-1"})
        return out
    ce_c = mc("CE"); pe_c = mc("PE")
    oi = update_oi_buildup(instrument, chain_rows, atm, step, spot, extra_fut_oi=extra.get("fut_oi") if extra.get("is_futures") else None)
    strad = round(cpr+ppr,1); em = round(strad*0.85,1); emp = round(em/max(spot,1e-9)*100.0,2)
    hv20 = tech.get("hv20"); ihv = round(aiv/hv20,2) if hv20 and hv20 > 0 else None
    atr = max(spot*cfg["atr_pct"], em*0.35)
    it = "Expanding" if aiv > 18 else ("Shrinking" if aiv < 11 else "Stable")
    ls = resolve_lot_size(instrument, expiry)
    return {"spot":round(spot,2),"spotChangePct":tech.get("gapPct",0.0),"underlyingSpot":round(extra.get("underlying_spot"),2) if extra.get("underlying_spot") else None,"basis":extra.get("basis"),"futOI":extra.get("fut_oi"),"futVol":extra.get("fut_vol"),"futDOI":oi.get("futDOI"),"isFutures":bool(extra.get("is_futures")),"atm":atm,"step":step,"shortLabel":cfg.get("short",cfg["label"]),"dte":dte,"vix":round(aiv,2),"pcr":round(pcr,2),"maxPain":mp,"callWall":hc["strike"],"putWall":hp["strike"],"volRatio":round(vr,2),"supertrendBull":tech.get("supertrendBull",True),"supertrendVal":tech.get("supertrendVal"),"emaBull":tech.get("emaBull",True),"ema9":tech.get("ema9"),"ema21":tech.get("ema21"),"adx":tech.get("adx",20.0),"pdi":tech.get("pdi",20.0),"mdi":tech.get("mdi",20.0),"rsi":tech.get("rsi",50.0),"macdBull":tech.get("macd",{}).get("bull",True),"macdHist":tech.get("macd",{}).get("hist",0.0),"vwapVal":tech.get("vwapVal"),"vwapBull":(spot >= tech.get("vwapVal")) if tech.get("vwapVal") else True,"cpr":tech.get("cpr"),"cprBull":(spot >= tech.get("cpr",{}).get("pivot",spot)) if tech.get("cpr") else True,"hv20":hv20,"ivHvRatio":ihv,"ivTrend":it,"prevHigh":tech.get("prevHigh"),"prevLow":tech.get("prevLow"),"prevClose":tech.get("prevClose"),"gapPct":tech.get("gapPct",0.0),"orb":orb,"callPremium":round(cpr,1),"putPremium":round(ppr,1),"atmCallDelta":round(cg["delta"],2),"atmPutDelta":round(pg["delta"],2),"gamma":round(cg["gamma"],4),"thetaCall":round(cg["theta"],1),"thetaPut":round(pg["theta"],1),"vega":round(cg["vega"],1),"straddle":strad,"expectedMove":em,"expectedMovePct":emp,"atr":round(atr,2),"chainCandidates":{"CE":ce_c,"PE":pe_c},"oiBuildup":oi["oiBuildup"],"oiHistory":oi["oiHistory"],"oiBias":oi["oiBias"],"totalCallDOI":oi["totalCallDOI"],"totalPutDOI":oi["totalPutDOI"],"oiChart":oi["oiChart"],"expiry":expiry or "","instrument":instrument,"label":cfg["label"],"lotSize":ls,"dataSource":ds,"isLive":is_live,"timestamp":datetime.now().isoformat(),"atmCallIV":round(civ,1),"atmPutIV":round(piv,1)}

_cache = {}; _cache_lock = threading.Lock()
def get_cache(i):
    if i not in _cache: _cache[i] = {"data":None,"ts":0.0}
    return _cache[i]

HTML_PAGE = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1.0">
<title>Multi-Instrument Options & Futures Dashboard</title>
<style>
:root{--bg:#0b1018;--card:#111722;--border:#222c3e;--text:#e7edf7;--muted:#8a9bb5;--green:#4ae36c;--red:#f25c5c;--amber:#f5a623;--blue:#3d8bff;--purple:#9b6dff}
*{box-sizing:border-box;margin:0;padding:0}
body{background:var(--bg);color:var(--text);font-family:Inter,system-ui,-apple-system,Segoe UI,Roboto,sans-serif;padding:16px;min-height:100vh}
.tabs{display:flex;gap:8px;margin-bottom:12px;max-width:1520px;margin:0 auto 12px;flex-wrap:wrap}
.tab{background:var(--card);border:1px solid var(--border);color:var(--muted);padding:9px 16px;border-radius:10px;cursor:pointer;font-weight:600;font-size:13px}
.tab.active{background:var(--blue);color:#fff;border-color:var(--blue)}
.grid{display:grid;grid-template-columns:repeat(12,1fr);gap:12px;max-width:1520px;margin:0 auto;align-items:start}
.card{background:var(--card);border:1px solid var(--border);border-radius:12px;padding:14px;overflow:hidden}
.card h3{font-size:11.5px;text-transform:uppercase;letter-spacing:.08em;color:var(--muted);margin-bottom:10px;font-weight:600}
.col-12{grid-column:span 12}.col-7{grid-column:span 7}.col-5{grid-column:span 5}.col-4{grid-column:span 4}.col-6{grid-column:span 6}
@media(max-width:1180px){.col-7,.col-5{grid-column:span 12}}@media(max-width:1000px){.col-4,.col-6{grid-column:span 12}}
.signal-banner{display:flex;align-items:center;justify-content:space-between;padding:14px 18px;border-radius:12px;background:linear-gradient(135deg,#0f2620,#101c2b);border:1px solid var(--border)}
.signal-banner.bull{border-left:5px solid var(--green)}.signal-banner.bear{border-left:5px solid var(--red)}.signal-banner.neutral{border-left:5px solid var(--amber)}.signal-banner.err{border-left:5px solid var(--red)}
.signal-label{font-size:24px;font-weight:800;letter-spacing:-.02em}
.signal-sub{font-size:12.5px;color:var(--muted);margin-top:3px;max-width:760px}
.badge{display:inline-block;padding:4px 10px;border-radius:20px;font-size:11px;font-weight:700;letter-spacing:.04em}
.badge.green{background:rgba(0,200,150,.15);color:var(--green)}.badge.red{background:rgba(255,77,106,.15);color:var(--red)}.badge.amber{background:rgba(245,166,35,.15);color:var(--amber)}
.metric-row{display:flex;justify-content:space-between;align-items:center;padding:8px 0;border-bottom:1px solid rgba(31,43,66,.6);font-size:13px}
.metric-row:last-child{border-bottom:none}
.metric-label{color:var(--muted);font-size:12px}
.metric-value{font-weight:700;font-variant-numeric:tabular-nums}
.v-green{color:var(--green)}.v-red{color:var(--red)}.v-amber{color:var(--amber)}.v-blue{color:var(--blue)}.v-purple{color:var(--purple)}
table{width:100%;border-collapse:collapse;font-size:12.5px}
th{text-align:left;padding:8px 7px;color:var(--muted);font-weight:600;border-bottom:1px solid var(--border);font-size:10.5px;text-transform:uppercase;letter-spacing:.06em}
td{padding:8px 7px;border-bottom:1px solid rgba(31,43,66,.5);font-variant-numeric:tabular-nums}
tr:last-child td{border-bottom:none}
.trade-box{display:grid;grid-template-columns:repeat(3,1fr);gap:9px;margin-top:4px}
@media(max-width:760px){.trade-box{grid-template-columns:1fr 1fr}}
.trade-item{background:rgba(255,255,255,.03);border:1px solid var(--border);border-radius:10px;padding:9px 11px}
.trade-item .k{font-size:10px;color:var(--muted);text-transform:uppercase;letter-spacing:.06em}
.trade-item .v{font-size:17px;font-weight:800;margin-top:3px;font-variant-numeric:tabular-nums}
.note{font-size:10.5px;color:var(--muted);line-height:1.5;margin-top:8px;padding-top:8px;border-top:1px solid var(--border)}
.source{text-align:center;font-size:11px;color:var(--muted);margin-top:16px;padding-top:10px;border-top:1px solid var(--border)}
button{background:var(--blue);color:#fff;border:none;border-radius:8px;padding:8px 14px;font-size:12.5px;font-weight:600;cursor:pointer}
button:hover{opacity:.92}
button.pill-btn{background:transparent;border:1px solid var(--border);color:var(--muted);padding:5px 10px;border-radius:7px;font-size:11px}
button.pill-btn.active{background:rgba(61,139,255,.18);border-color:var(--blue);color:#fff}
.row-actions{display:flex;gap:10px;margin-top:10px;align-items:center;flex-wrap:wrap}
.refresh-tag{font-size:11px;color:var(--muted)}
.oi-top{display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;margin-bottom:6px}
.oi-title{font-size:14.5px;font-weight:700;color:#fff;letter-spacing:-.01em}
.oi-subtitle{font-size:11px;color:#4da3ff;margin-left:6px;font-weight:500}
.oi-switch{display:flex;align-items:center;gap:6px;font-size:11.5px;color:var(--text)}
.switch-track{width:36px;height:19px;border-radius:12px;background:var(--blue);position:relative;cursor:pointer;display:inline-block;vertical-align:middle}
.switch-knob{position:absolute;top:2px;right:2px;width:15px;height:15px;border-radius:50%;background:#fff;transition:.2s}
.switch-track.off{background:#2a364b}.switch-track.off .switch-knob{right:auto;left:2px}
.new-badge{background:#f5b82e;color:#111;font-size:9px;font-weight:800;padding:1px 4px;border-radius:3px;margin-left:3px}
.oi-canvas-wrap{width:100%;position:relative}
.oi-legend-row{display:flex;justify-content:center;gap:10px 14px;flex-wrap:wrap;margin-top:6px;font-size:11px;color:var(--muted)}
.leg-item{display:flex;align-items:center;gap:5px}
.leg-box{width:11px;height:11px;border-radius:2px;display:inline-block}
.oi-slider-row{display:flex;align-items:center;gap:8px;margin-top:10px;font-size:11px;color:var(--muted)}
.oi-slider{flex:1;height:5px;border-radius:4px;background:#253148;position:relative}
.oi-slider-fill{position:absolute;left:0;top:0;bottom:0;border-radius:4px;background:linear-gradient(90deg,#3d8bff,#5ab0ff)}
.oi-slider-knob{position:absolute;top:-4px;width:13px;height:13px;border-radius:50%;background:#4da3ff;border:2px solid #fff;transform:translateX(-50%)}
.oi-intervals{display:flex;gap:5px;flex-wrap:wrap;margin-top:10px}
.oi-footer{display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;margin-top:12px;padding-top:10px;border-top:1px solid var(--border)}
.oi-footer-left{background:#0c111a;border:1px solid var(--border);border-radius:7px;padding:7px 10px;font-size:11.5px;font-weight:700}
.oi-footer-stats{display:flex;gap:14px;flex-wrap:wrap;font-size:12px}
.oi-stat-label{color:var(--muted);font-size:10.5px}
.oi-stat-val{font-weight:800;font-size:13px;margin-top:1px}
</style></head><body>

<div class="tabs">
  <div class="tab active" data-symbol="NIFTY" onclick="switchTab('NIFTY')">NIFTY 50</div>
  <div class="tab" data-symbol="NIFTYFUT" onclick="switchTab('NIFTYFUT')">NSE FUTURES</div>
  <div class="tab" data-symbol="BANKNIFTY" onclick="switchTab('BANKNIFTY')">BANK NIFTY</div>
  <div class="tab" data-symbol="SENSEX" onclick="switchTab('SENSEX')">SENSEX</div>
  <div class="tab" data-symbol="CRUDEOIL" onclick="switchTab('CRUDEOIL')">CRUDE OIL</div>
  <div class="tab" data-symbol="NATURALGAS" onclick="switchTab('NATURALGAS')">NATURAL GAS</div>
  <div class="tab" data-symbol="STOCKFUT" onclick="switchTab('STOCKFUT')">STOCK FUTURES</div>
</div>

<div id="normalGrid" class="grid">
  <div class="col-12">
    <div id="signalBanner" class="signal-banner neutral">
      <div><div id="signalLabel" class="signal-label">LOADING…</div>
        <div id="signalSub" class="signal-sub">Fetching live data…</div></div>
      <div style="text-align:right">
        <div id="signalScore" class="badge amber">Score 0%</div>
        <div style="font-size:11px;color:var(--muted);margin-top:5px" id="lastUpdate">—</div>
        <div style="font-size:11px;color:var(--blue);margin-top:2px" id="countdown">Next refresh in —</div>
      </div>
    </div>
  </div>

  <div class="col-7 card">
    <h3>Trade Plan</h3>
    <div class="trade-box">
      <div class="trade-item"><div class="k">Action / Grade</div><div class="v" id="action">—</div></div>
      <div class="trade-item"><div class="k">Strike / Instrument</div><div class="v" id="instrument">—</div></div>
      <div class="trade-item"><div class="k">Entry</div><div class="v v-blue" id="entry">—</div></div>
      <div class="trade-item"><div class="k">Stop Loss</div><div class="v v-red" id="stopLoss">—</div></div>
      <div class="trade-item"><div class="k">Target 1</div><div class="v v-green" id="target1">—</div></div>
      <div class="trade-item"><div class="k">Target 2</div><div class="v v-green" id="target2">—</div></div>
      <div class="trade-item"><div class="k">Target 3</div><div class="v v-green" id="target3">—</div></div>
      <div class="trade-item"><div class="k">Risk per lot</div><div class="v v-amber" id="riskLot">—</div></div>
      <div class="trade-item"><div class="k">Spot/Fut SL</div><div class="v v-red" id="spotSL">—</div></div>
      <div class="trade-item"><div class="k">Spot/Fut T1/T2</div><div class="v v-green" id="spotTargets">—</div></div>
      <div class="trade-item"><div class="k">Lots for ₹10k</div><div class="v v-blue" id="lots10k">—</div></div>
      <div class="trade-item"><div class="k">Expected Move</div><div class="v v-purple" id="expMove">—</div></div>
    </div>
    <div class="note" id="tradeNote">—</div>
  </div>

  <div class="col-5 card">
    <div class="oi-top">
      <div><span class="oi-title" id="oiTitle">Open Interest</span>
        <span class="oi-subtitle">How to read this?</span></div>
      <div class="oi-switch" onclick="toggleOiSwitch()">
        <span class="switch-track" id="oiSwitchTrack"><span class="switch-knob"></span></span>
        <span>Show OI change</span><span class="new-badge">New</span>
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
      <div class="oi-slider"><div class="oi-slider-fill" id="oiSliderFill" style="width:10%"></div>
        <div class="oi-slider-knob" id="oiSliderKnob" style="left:10%"></div></div>
      <span id="oiCloseLabel">3:30 PM</span>
    </div>
    <div class="oi-intervals" id="oiIntervals">
      <button class="pill-btn" data-min="5" onclick="setOiInterval(5,this)">5m</button>
      <button class="pill-btn" data-min="10" onclick="setOiInterval(10,this)">10m</button>
      <button class="pill-btn" data-min="15" onclick="setOiInterval(15,this)">15m</button>
      <button class="pill-btn" data-min="30" onclick="setOiInterval(30,this)">30m</button>
      <button class="pill-btn" data-min="60" onclick="setOiInterval(60,this)">1Hr</button>
      <button class="pill-btn" data-min="120" onclick="setOiInterval(120,this)">2Hrs</button>
      <button class="pill-btn" data-min="180" onclick="setOiInterval(180,this)">3Hrs</button>
      <button class="pill-btn active" data-min="full" onclick="setOiInterval('full',this)">Full Day</button>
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
    <div class="metric-row" id="basisRow" style="display:none"><span class="metric-label">Basis / Fut OI</span><span class="metric-value" id="basisVal">—</span></div>
    <div class="metric-row"><span class="metric-label">ATM IV / VIX</span><span class="metric-value" id="vix">—</span></div>
    <div class="metric-row"><span class="metric-label">IV Trend</span><span class="metric-value" id="ivTrend">—</span></div>
    <div class="metric-row"><span class="metric-label">HV20 / IV-HV</span><span class="metric-value" id="hvRatio">—</span></div>
    <div class="metric-row"><span class="metric-label">ATM Strike</span><span class="metric-value" id="atmStrike">—</span></div>
    <div class="metric-row"><span class="metric-label">Expiry</span><span class="metric-value" id="expiry">—</span></div>
    <div class="metric-row"><span class="metric-label">DTE</span><span class="metric-value" id="dte">—</span></div>
    <div class="metric-row"><span class="metric-label">Gap vs Prev Close</span><span class="metric-value" id="gap">—</span></div>
    <div class="note">IV/HV &gt; 1.2 = options rich. IV shrinking + high DTE is negative for buyers.</div>
  </div>

  <div class="col-4 card">
    <h3>Option Chain & OI Structure</h3>
    <div class="metric-row"><span class="metric-label">PCR (OI)</span><span class="metric-value" id="pcr">—</span></div>
    <div class="metric-row"><span class="metric-label">Max Pain</span><span class="metric-value" id="maxPain">—</span></div>
    <div class="metric-row"><span class="metric-label">Highest Call OI</span><span class="metric-value v-red" id="callWall">—</span></div>
    <div class="metric-row"><span class="metric-label">Highest Put OI</span><span class="metric-value v-green" id="putWall">—</span></div>
    <div class="metric-row"><span class="metric-label">ATM Call/Put Vol</span><span class="metric-value" id="atmVolRatio">—</span></div>
    <div class="metric-row"><span class="metric-label">Day ΔCall OI</span><span class="metric-value" id="dCall">—</span></div>
    <div class="metric-row"><span class="metric-label">Day ΔPut OI</span><span class="metric-value" id="dPut">—</span></div>
    <div class="metric-row"><span class="metric-label">OI Bias</span><span class="metric-value" id="oiBias">—</span></div>
    <div class="note">Rising Put OI + price holding above = support. Rising Call OI near resistance = sellers active.</div>
  </div>

  <div class="col-4 card">
    <h3>Trend & Structure</h3>
    <div class="metric-row"><span class="metric-label">Supertrend</span><span class="metric-value" id="supertrend">—</span></div>
    <div class="metric-row"><span class="metric-label">EMA 9 vs 21</span><span class="metric-value" id="ema">—</span></div>
    <div class="metric-row"><span class="metric-label">Price vs VWAP</span><span class="metric-value" id="vwap">—</span></div>
    <div class="metric-row"><span class="metric-label">ADX / +DI / -DI</span><span class="metric-value" id="adx">—</span></div>
    <div class="metric-row"><span class="metric-label">RSI</span><span class="metric-value" id="rsi">—</span></div>
    <div class="metric-row"><span class="metric-label">MACD Hist</span><span class="metric-value" id="macd">—</span></div>
    <div class="metric-row"><span class="metric-label">CPR (P / TC / BC)</span><span class="metric-value" id="cpr">—</span></div>
    <div class="metric-row"><span class="metric-label">ORB (15m)</span><span class="metric-value" id="orb">—</span></div>
    <div class="metric-row"><span class="metric-label">Prev Day H / L</span><span class="metric-value" id="prevDay">—</span></div>
    <div class="note">Best intraday entries when Supertrend + VWAP + EMA + ORB + ADX align with OI buildup.</div>
  </div>

  <div class="col-6 card">
    <h3>ATM Greeks (Black-Scholes)</h3>
    <table><thead><tr><th>Greek</th><th>Call</th><th>Put</th><th>Interpretation</th></tr></thead>
    <tbody id="greeksBody"></tbody></table>
    <div class="note">Delta=direction; Gamma=convexity; Theta=time decay; Vega=IV sensitivity.</div>
  </div>

  <div class="col-6 card">
    <h3>Signal Checklist</h3>
    <table><thead><tr><th style="width:32px">#</th><th>Factor</th><th>Status</th><th>Detail</th></tr></thead>
    <tbody id="checklistBody"></tbody></table>
    <div class="row-actions">
      <button onclick="manualRefresh()">Refresh Now</button>
      <span class="refresh-tag" id="sourceTag">Source: —</span>
    </div>
    <div class="note">Educational use only. Not investment advice.</div>
  </div>

  <div class="col-12 source">Multi-Instrument Options & Futures Dashboard · Pro Confluence Edition · Not investment advice</div>
</div>

<div id="scannerGrid" class="grid" style="display:none">
  <div class="col-12">
    <div id="scannerBanner" class="signal-banner neutral">
      <div><div id="scannerLabel" class="signal-label">SCANNING…</div>
        <div id="scannerSub" class="signal-sub">Analyzing NSE stock futures for 1-month high-probability setups…</div></div>
      <div style="text-align:right">
        <div id="scannerCount" class="badge amber">0 candidates</div>
        <div style="font-size:11px;color:var(--muted);margin-top:5px" id="scannerUpdate">—</div>
      </div>
    </div>
  </div>
  <div class="col-12 card">
    <h3>NSE Stock Futures — High Probability Setups (≥70 pts, 1-Month Horizon)</h3>
    <div class="row-actions" style="margin-bottom:10px">
      <button class="pill-btn active" data-sfilter="all" onclick="filterScanner('all',this)">All</button>
      <button class="pill-btn" data-sfilter="BULL" onclick="filterScanner('BULL',this)">🟢 Bullish only</button>
      <button class="pill-btn" data-sfilter="BEAR" onclick="filterScanner('BEAR',this)">🔴 Bearish only</button>
      <button class="pill-btn" data-sfilter="A" onclick="filterScanner('A',this)">Grade A+/A</button>
      <button class="pill-btn" data-sfilter="70pt" onclick="filterScanner('70pt',this)">≥70 pts only</button>
    </div>
    <div style="overflow-x:auto">
      <table id="scannerTable">
        <thead><tr>
          <th>Symbol</th><th>Sector</th><th>LTP</th><th>Bias</th><th>Entry</th>
          <th>Stop Loss</th><th>Target 1</th><th>Target 2</th><th>Pts Potential</th>
          <th>Risk (pts)</th><th>R:R</th><th>RSI</th><th>ADX</th>
          <th>ST/EMA/MACD</th><th>Expiry (DTE)</th><th>Lot</th><th>Pattern</th><th>Score</th>
        </tr></thead>
        <tbody id="scannerBody"></tbody>
      </table>
    </div>
    <div class="note" id="scannerNote">—</div>
  </div>
  <div class="col-6 card"><h3>Top Bullish Setups</h3><div id="topBull"></div></div>
  <div class="col-6 card"><h3>Top Bearish Setups</h3><div id="topBear"></div></div>
  <div class="col-12 source">NSE Stock Futures Scanner · 1-Month Horizon · Not investment advice</div>
</div>

<script>
const REFRESH_INTERVAL_MS = 5*60*1000;
let nextRefreshAt = Date.now() + REFRESH_INTERVAL_MS;
let currentSymbol = "NIFTY";
let state = null;
let oiIntervalMode = "full";
let showOiChange = true;
let scannerFilter = "all";

function switchTab(s){
  currentSymbol = s;
  document.querySelectorAll(".tab").forEach(t => t.classList.toggle("active", t.dataset.symbol === s));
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

function filterScanner(mode, btn){
  scannerFilter = mode;
  document.querySelectorAll("#scannerGrid .pill-btn").forEach(b => b.classList.remove("active"));
  if (btn) btn.classList.add("active");
  if (state && currentSymbol === "STOCKFUT") renderScanner(state);
}

function formatIndianOI(v){
  const n = Math.abs(Number(v)||0);
  const s = v < 0 ? "-" : "";
  if (n >= 1e7) return s+(n/1e7).toFixed(2)+"Cr";
  if (n >= 1e5) return s+(n/1e5).toFixed(0)+"L";
  if (n >= 1e3) return s+(n/1e3).toFixed(0)+"K";
  return s+Math.round(n);
}

function seriesSliceValue(series, mb){
  if (!series || !series.length) return 0;
  if (mb === "full") return series[0].v;
  const idx = Math.max(0, series.length-1-Math.round(mb/5));
  return series[idx].v;
}

function renderOiChart(d){
  const wrap = document.getElementById("oiChartWrap");
  const chart = d.oiChart;
  if (!chart || !chart.strikes || !chart.strikes.length){
    wrap.innerHTML = '<div style="color:var(--muted);font-size:12px;padding:16px">OI chart unavailable</div>';
    return;
  }
  document.getElementById("oiTitle").textContent = `OI · ${chart.dateLabel||""}`;
  document.getElementById("oiDateBadge").textContent = `OI on ${chart.dateLabel||""}`;
  document.getElementById("oiOpenLabel").textContent = chart.openLabel || "9:15 AM";
  document.getElementById("oiCloseLabel").textContent = chart.closeLabel || "3:30 PM";
  const frac = Math.max(6, Math.min(96, Math.round((chart.elapsedFraction||0.35)*100)));
  document.getElementById("oiSliderFill").style.width = frac+"%";
  document.getElementById("oiSliderKnob").style.left = frac+"%";
  document.getElementById("oiTotalCall").textContent = formatIndianOI(chart.totalCallOI||0);
  document.getElementById("oiTotalPut").textContent = formatIndianOI(chart.totalPutOI||0);
  document.getElementById("oiPcr").textContent = (chart.pcr??d.pcr).toFixed(2);
  document.getElementById("oiSpotLabel").textContent = d.shortLabel || "NIFTY";
  const chg = d.spotChangePct||0;
  document.getElementById("oiSpotVal").innerHTML = `${(chart.spot||d.spot).toFixed(2)} <span style="color:${chg>=0?'var(--green)':'var(--red)'}">${(chg>=0?'+':'')+chg.toFixed(2)}%</span>`;

  const all = chart.strikes.slice().sort((a,b)=>a.strike-b.strike);
  const atmRef = chart.atm || d.atm || (chart.spot || d.spot);
  let focus = 0, best = Infinity;
  all.forEach((s,idx)=>{ const dist=Math.abs(s.strike-atmRef); if (dist<best){best=dist;focus=idx;} });
  const start = Math.max(0, focus-5), end = Math.min(all.length, focus+6);
  const strikes = all.slice(start, end).map(s=>{
    const cc = s.call_oi||0, pc = s.put_oi||0;
    let ct, pt;
    if (oiIntervalMode === "full"){ ct = Math.max(100, cc-(s.call_doi_day||0)); pt = Math.max(100, pc-(s.put_doi_day||0)); }
    else { ct = seriesSliceValue(s.call_series, oiIntervalMode); pt = seriesSliceValue(s.put_series, oiIntervalMode); }
    return {strike:s.strike, call_oi:cc, put_oi:pc, call_doi:cc-ct, put_doi:pc-pt, call_base:ct, put_base:pt};
  });
  let maxVal = 0; strikes.forEach(s=>{ maxVal = Math.max(maxVal, s.call_oi, s.put_oi); });
  if (maxVal <= 0) maxVal = 100000;
  const niceMax = (()=>{ const steps=[1e5,2e5,5e5,1e6,2e6,5e6,1e7,2e7,5e7,1e8]; for (const st of steps){ if (maxVal <= st*1.15) return st; } return Math.ceil(maxVal/1e7)*1e7; })();
  const W=620, H=305, padL=46, padR=8, padT=34, padB=40;
  const plotW = W-padL-padR, plotH = H-padT-padB;
  const defs = `<defs>
    <pattern id="putHatch" width="6" height="6" patternTransform="rotate(45 0 0)" patternUnits="userSpaceOnUse"><rect width="6" height="6" fill="#4ae36c"></rect><rect width="3" height="6" fill="#27c94c"></rect></pattern>
    <pattern id="callHatch" width="6" height="6" patternTransform="rotate(45 0 0)" patternUnits="userSpaceOnUse"><rect width="6" height="6" fill="#f25c5c"></rect><rect width="3" height="6" fill="#d63b3b"></rect></pattern>
  </defs>`;
  let gridSvg = "";
  for (let i=0; i<=4; i++){
    const v = (niceMax/4)*i, y = padT+plotH-(i/4)*plotH;
    gridSvg += `<line x1="${padL}" y1="${y.toFixed(1)}" x2="${W-padR}" y2="${y.toFixed(1)}" stroke="rgba(255,255,255,.06)" stroke-width="1"></line>`;
    gridSvg += `<text x="${padL-6}" y="${(y+3).toFixed(1)}" fill="#8a9bb5" font-size="9.5" text-anchor="end">${i===0?"0":formatIndianOI(v)}</text>`;
  }
  const n = strikes.length, gw = plotW/n, bw = Math.max(7, Math.min(15, gw*0.34));
  let barsSvg = "";
  strikes.forEach((s, i)=>{
    const cx = padL+i*gw+gw/2;
    const drawBar = (x, total, base, doi, isCall)=>{
      const fullH = (total/niceMax)*plotH, yBase = padT+plotH, yTop = yBase-fullH;
      const sc = isCall?"#f25c5c":"#4ae36c", hu = isCall?"url(#callHatch)":"url(#putHatch)";
      if (!showOiChange) return `<rect x="${x.toFixed(1)}" y="${yTop.toFixed(1)}" width="${bw}" height="${Math.max(fullH,1).toFixed(1)}" rx="1" fill="${sc}"></rect>`;
      const chH = Math.min(fullH, (Math.abs(doi)/niceMax)*plotH), bH = Math.max(0, fullH-chH), yS = yBase-bH;
      let svg = "";
      if (bH > 0.5) svg += `<rect x="${x.toFixed(1)}" y="${yS.toFixed(1)}" width="${bw}" height="${bH.toFixed(1)}" fill="${sc}"></rect>`;
      if (chH > 0.5){
        if (doi >= 0) svg += `<rect x="${x.toFixed(1)}" y="${(yS-chH).toFixed(1)}" width="${bw}" height="${chH.toFixed(1)}" fill="${hu}" stroke="${sc}" stroke-width="0.7"></rect>`;
        else svg += `<rect x="${x.toFixed(1)}" y="${(yS-chH).toFixed(1)}" width="${bw}" height="${chH.toFixed(1)}" fill="rgba(11,16,24,.65)" stroke="${sc}" stroke-width="1.2"></rect>`;
      }
      return svg;
    };
    barsSvg += drawBar(cx-bw-1, s.put_oi, s.put_base, s.put_doi, false);
    barsSvg += drawBar(cx+1, s.call_oi, s.call_base, s.call_doi, true);
    const ly = padT+plotH+11;
    barsSvg += `<text x="${cx.toFixed(1)}" y="${ly}" fill="#8a9bb5" font-size="9.5" text-anchor="end" transform="rotate(-45 ${cx.toFixed(1)} ${ly})">${s.strike}</text>`;
  });
  let spotSvg = "";
  const sv = chart.spot || d.spot, mnS = strikes[0].strike, mxS = strikes[strikes.length-1].strike;
  if (sv >= mnS && sv <= mxS && n > 1){
    const fx = (sv-mnS)/(mxS-mnS), sx = padL+gw/2+fx*(plotW-gw);
    spotSvg += `<line x1="${sx.toFixed(1)}" y1="${padT-5}" x2="${sx.toFixed(1)}" y2="${padT+plotH}" stroke="#cfe2ff" stroke-width="1.2" stroke-dasharray="4 3"></line>`;
    const bW = 102, bx = Math.max(padL, Math.min(W-padR-bW, sx-bW/2));
    spotSvg += `<rect x="${bx.toFixed(1)}" y="5" width="${bW}" height="21" rx="4" fill="#070b12" stroke="#2a3a55"></rect>`;
    spotSvg += `<text x="${(bx+bW/2).toFixed(1)}" y="19" fill="#e7edf7" font-size="10.5" font-weight="700" text-anchor="middle">${(d.shortLabel||"NIFTY")} ${sv.toFixed(2)}</text>`;
  }
  wrap.innerHTML = `<svg viewBox="0 0 ${W} ${H}" style="width:100%;height:auto;display:block">${defs}${gridSvg}${barsSvg}${spotSvg}</svg>`;
  const iLab = oiIntervalMode === "full" ? "Full Day" : `Last ${oiIntervalMode}m`;
  document.getElementById("oiNote").textContent = `Interval: ${iLab} · ${showOiChange?"Hatched=Increase, Hollow=Decrease":"Total OI view"} · Bias: ${d.oiBias||"—"}`;
}

function evaluate(d){
  const checks = [];
  const bt = d.supertrendBull;
  checks.push({name:"Supertrend", pass:true, neutral:true, bull:bt, detail:bt?"Bullish":"Bearish", weight:2});
  checks.push({name:"EMA 9 vs 21", pass:d.emaBull===bt, neutral:false, bull:d.emaBull, detail:`EMA9 ${d.ema9} vs EMA21 ${d.ema21}`, weight:1.5});
  checks.push({name:"Price vs VWAP", pass:d.vwapBull===bt, neutral:false, bull:d.vwapBull, detail:`Spot ${d.spot} vs VWAP ${d.vwapVal??"—"}`, weight:1.5});
  const rb = d.rsi>=50 && d.rsi<=80, rr = d.rsi>=20 && d.rsi<=50;
  checks.push({name:"RSI momentum zone", pass:bt?rb:rr, neutral:false, bull:d.rsi>=50, detail:`RSI=${d.rsi}`, weight:1});
  checks.push({name:"MACD histogram", pass:d.macdBull===bt, neutral:false, bull:d.macdBull, detail:`Hist=${d.macdHist}`, weight:1.5});
  const db = d.pdi>=d.mdi, ao = d.adx>=18 && (db===bt);
  checks.push({name:"ADX / DI trend", pass:ao, neutral:false, bull:db, detail:`ADX ${d.adx}, +DI ${d.pdi}, -DI ${d.mdi}`, weight:1.5});
  checks.push({name:"CPR position", pass:d.cpr?(d.cprBull===bt):false, neutral:false, bull:d.cprBull, detail:d.cpr?`Pivot ${d.cpr.pivot}, width ${d.cpr.width_pct}%`:"—", weight:1});
  const ou = d.orb && d.orb.state === "Breakout Up", od = d.orb && d.orb.state === "Breakout Down";
  checks.push({name:"ORB breakout", pass:bt?ou:od, neutral:false, bull:ou, detail:d.orb?`${d.orb.state} (${d.orb.low}-${d.orb.high})`:"—", weight:1});
  const pb = d.pcr>=1.03, prb = d.pcr<=0.97;
  checks.push({name:"PCR (OI)", pass:bt?pb:prb, neutral:false, bull:d.pcr>=1.0, detail:`PCR=${d.pcr}`, weight:1.5});
  const ob = d.totalPutDOI>0 && d.totalPutDOI>=Math.abs(d.totalCallDOI), orr = d.totalCallDOI>0 && d.totalCallDOI>=Math.abs(d.totalPutDOI);
  checks.push({name:"OI build-up", pass:bt?ob:orr, neutral:false, bull:ob, detail:`ΔC ${d.totalCallDOI}, ΔP ${d.totalPutDOI}`, weight:1.5});
  const amp = d.spot>=d.maxPain;
  checks.push({name:"Max Pain relation", pass:amp===bt, neutral:false, bull:amp, detail:`${d.spot} vs ${d.maxPain}`, weight:1});
  const ivr = d.ivHvRatio!==null && d.ivHvRatio>1.2, ivf = d.ivTrend!=="Shrinking" && !ivr;
  checks.push({name:"IV vs HV edge", pass:ivf, neutral:true, detail:d.ivHvRatio!==null?`IV/HV=${d.ivHvRatio}, IV ${d.ivTrend}`:`IV ${d.ivTrend}`, weight:1});
  checks.push({name:"DTE ≥ 1", pass:d.dte>=1, neutral:true, detail:`DTE=${d.dte}`, weight:1});
  let pdP = true, pdD = "—";
  if (d.prevHigh && d.prevLow){
    if (bt){ pdP = d.spot>=d.prevLow; pdD = `Above PL ${d.prevLow}`; }
    else { pdP = d.spot<=d.prevHigh; pdD = `Below PH ${d.prevHigh}`; }
  }
  checks.push({name:"Prev Day structure", pass:pdP, neutral:false, bull:bt, detail:pdD, weight:1});
  const vb = d.volRatio>=1.15, vbr = d.volRatio<=0.87;
  checks.push({name:"ATM Vol ratio", pass:bt?vb:vbr, neutral:false, bull:d.volRatio>=1.0, detail:`Call/Put=${d.volRatio}`, weight:1});
  let score = 0, mx = 0;
  checks.forEach(c=>{ mx += c.weight; if (c.pass){ if (c.neutral) score += c.weight; else if (c.bull===bt) score += c.weight; else score += c.weight*0.25; } });
  const pct = mx>0 ? (score/mx)*100 : 0;
  let dir = "NEUTRAL";
  if (pct>=48 && bt) dir = "BULL";
  if (pct>=48 && !bt) dir = "BEAR";
  let gr = "NO TRADE";
  if (pct>=75) gr="A+"; else if (pct>=63) gr="A"; else if (pct>=55) gr="B"; else if (pct>=48) gr="C";
  return {checks, score:Math.round(score*10)/10, maxScore:mx, pct:Math.round(pct), direction:dir, grade:gr};
}

function pickCandidate(d, dir, gr, dte){
  const side = dir==="BULL" ? "CE" : "PE";
  const list = (d.chainCandidates && d.chainCandidates[side]) || [];
  if (!list.length) return null;
  if ((gr==="A+"||gr==="A") && dte>=2){
    const itm = list.find(c=>c.tag==="ITM-1");
    if (itm) return {...itm, side};
  }
  const atm = list.find(c=>c.tag==="ATM") || list[0];
  return {...atm, side};
}

function buildPlan(d, ev){
  if (ev.direction === "NEUTRAL") return null;
  const isBull = ev.direction === "BULL";
  const sr = Math.max(d.atr||0, d.spot*0.002);
  const sSL = isBull ? +(d.spot-sr).toFixed(2) : +(d.spot+sr).toFixed(2);
  const sT1 = isBull ? +(d.spot+sr).toFixed(2) : +(d.spot-sr).toFixed(2);
  const sT2 = isBull ? +(d.spot+sr*2).toFixed(2) : +(d.spot-sr*2).toFixed(2);
  const sT3 = isBull ? +(d.spot+sr*3).toFixed(2) : +(d.spot-sr*3).toFixed(2);
  const cand = pickCandidate(d, ev.direction, ev.grade, d.dte);
  const eq = cand ? `${cand.strike} ${cand.side} (₹${cand.premium})` : "—";
  if (d.isFutures){
    const rp = Math.abs(d.spot-sSL), rl = Math.round(rp*d.lotSize), l10k = Math.floor(10000/Math.max(rl,1));
    return {isFut:true, action:(isBull?"BUY FUT":"SHORT FUT")+" ("+ev.grade+")", instrument:`${d.label} (EqOpt: ${eq})`, entry:+d.spot.toFixed(2), stopLoss:sSL, target1:sT1, target2:sT2, target3:sT3, risk:+rp.toFixed(2), riskLot:rl, spotSL:sSL, spotT1:sT1, spotT2:sT2, lots10k:l10k, entryPrefix:"", unitSuffix:" pts"};
  }
  if (!cand) return null;
  const entry = cand.premium;
  if (!entry || entry <= 0) return null;
  const dA = Math.max(0.25, Math.abs(cand.delta)||0.5);
  const rawR = dA*sr, optR = Math.max(entry*0.20, Math.min(entry*0.35, rawR));
  const SL = +(entry-optR).toFixed(1), rk = +(entry-SL).toFixed(2);
  const T1 = +(entry+rk*1).toFixed(1), T2 = +(entry+rk*2).toFixed(1), T3 = +(entry+rk*3).toFixed(1);
  const rL = Math.round(rk*d.lotSize), l10k = Math.floor(10000/Math.max(rL,1));
  const om = +(optR/dA).toFixed(2);
  const oST1 = isBull ? +(d.spot+om).toFixed(2) : +(d.spot-om).toFixed(2);
  const oST2 = isBull ? +(d.spot+om*2).toFixed(2) : +(d.spot-om*2).toFixed(2);
  return {isFut:false, action:(isBull?"BUY CALL":"BUY PUT")+" ("+ev.grade+")", instrument:`${d.label} ${cand.strike} ${cand.side} (${cand.tag})`, entry:+entry.toFixed(1), stopLoss:SL, target1:T1, target2:T2, target3:T3, risk:rk, riskLot:rL, spotSL:sSL, spotT1:oST1, spotT2:oST2, lots10k:l10k, entryPrefix:"₹", unitSuffix:""};
}

function render(){
  const d = state;
  if (!d) return;
  if (currentSymbol === "STOCKFUT"){ renderScanner(d); return; }
  document.getElementById("scannerGrid").style.display = "none";
  document.getElementById("normalGrid").style.display = "";
  if (d.error && !d.spot){
    document.getElementById("signalBanner").className = "signal-banner err";
    document.getElementById("signalLabel").textContent = "DATA ERROR";
    document.getElementById("signalSub").textContent = d.error;
    document.getElementById("signalScore").textContent = "—";
    return;
  }
  renderOiChart(d);
  const ev = evaluate(d);
  document.getElementById("signalBanner").className = "signal-banner " + (ev.direction==="BULL"?"bull":ev.direction==="BEAR"?"bear":"neutral");
  document.getElementById("signalLabel").textContent = ev.direction==="BULL"?"BULLISH — LONG BIAS":ev.direction==="BEAR"?"BEARISH — SHORT BIAS":"NO TRADE — WAIT";
  document.getElementById("signalSub").textContent = ev.direction==="NEUTRAL" ? `Confluence ${ev.pct}% below threshold. Wait for alignment.` : `Confluence ${ev.pct}% (${ev.grade}). Follow plan, honor stop.` + (d.error?" Note: "+d.error:"");
  const se = document.getElementById("signalScore");
  se.textContent = `Score ${ev.pct}% · Grade ${ev.grade}`;
  se.className = "badge " + (ev.pct>=55?"green":"amber");
  document.getElementById("lastUpdate").textContent = "Updated " + new Date().toLocaleTimeString();

  document.getElementById("spotLabel").textContent = d.isFutures ? "NIFTY Futures Last" : (d.label+" Spot");
  document.getElementById("spot").textContent = d.spot.toLocaleString();
  const br = document.getElementById("basisRow");
  if (d.isFutures){
    br.style.display = "flex";
    const b = d.basis!==null && d.basis!==undefined ? (d.basis>=0?"+"+d.basis:d.basis) : "—";
    const oi = d.futOI ? Number(d.futOI).toLocaleString() : "—";
    document.getElementById("basisVal").textContent = `${b} / OI ${oi}`;
  } else br.style.display = "none";

  document.getElementById("vix").textContent = d.vix+"%";
  document.getElementById("ivTrend").textContent = d.ivTrend;
  document.getElementById("ivTrend").className = "metric-value " + (d.ivTrend==="Expanding"?"v-green":d.ivTrend==="Shrinking"?"v-red":"v-amber");
  document.getElementById("hvRatio").textContent = d.hv20!==null && d.hv20!==undefined ? `${d.hv20}% / ${d.ivHvRatio??"—"}` : "—";
  document.getElementById("atmStrike").textContent = d.atm;
  document.getElementById("expiry").textContent = d.expiry || "—";
  document.getElementById("dte").textContent = d.dte;
  document.getElementById("dte").className = "metric-value " + (d.dte<=1?"v-red":"v-green");
  document.getElementById("gap").textContent = (d.gapPct>=0?"+":"")+d.gapPct+"%";

  document.getElementById("pcr").textContent = d.pcr;
  document.getElementById("pcr").className = "metric-value " + (d.pcr>=1?"v-green":"v-red");
  document.getElementById("maxPain").textContent = d.maxPain;
  document.getElementById("callWall").textContent = d.callWall;
  document.getElementById("putWall").textContent = d.putWall;
  document.getElementById("atmVolRatio").textContent = d.volRatio;
  document.getElementById("atmVolRatio").className = "metric-value " + (d.volRatio>=1.15?"v-green":d.volRatio<=0.87?"v-red":"v-amber");
  document.getElementById("dCall").textContent = formatIndianOI(d.totalCallDOI??0);
  document.getElementById("dCall").className = "metric-value " + ((d.totalCallDOI??0)>0?"v-red":"v-green");
  document.getElementById("dPut").textContent = formatIndianOI(d.totalPutDOI??0);
  document.getElementById("dPut").className = "metric-value " + ((d.totalPutDOI??0)>0?"v-green":"v-red");
  document.getElementById("oiBias").textContent = d.oiBias || "—";

  document.getElementById("supertrend").textContent = d.supertrendBull ? "BULLISH" : "BEARISH";
  document.getElementById("supertrend").className = "metric-value " + (d.supertrendBull?"v-green":"v-red");
  document.getElementById("ema").textContent = `${d.ema9??"—"} / ${d.ema21??"—"}`;
  document.getElementById("ema").className = "metric-value " + (d.emaBull?"v-green":"v-red");
  document.getElementById("vwap").textContent = d.vwapVal!==null && d.vwapVal!==undefined ? (d.vwapBull?`Above (${d.vwapVal})`:`Below (${d.vwapVal})`) : "—";
  document.getElementById("vwap").className = "metric-value " + (d.vwapBull?"v-green":"v-red");
  document.getElementById("adx").textContent = `${d.adx} / ${d.pdi} / ${d.mdi}`;
  document.getElementById("adx").className = "metric-value " + (d.adx>=18?"v-green":"v-amber");
  document.getElementById("rsi").textContent = d.rsi;
  const ro = d.supertrendBull ? (d.rsi>=50 && d.rsi<=80) : (d.rsi>=20 && d.rsi<=50);
  document.getElementById("rsi").className = "metric-value " + (ro?"v-green":"v-amber");
  document.getElementById("macd").textContent = d.macdHist;
  document.getElementById("macd").className = "metric-value " + (d.macdBull?"v-green":"v-red");
  document.getElementById("cpr").textContent = d.cpr ? `${d.cpr.pivot} / ${d.cpr.tc} / ${d.cpr.bc}` : "—";
  document.getElementById("orb").textContent = d.orb ? d.orb.state : "—";
  document.getElementById("orb").className = "metric-value " + (d.orb && d.orb.state==="Breakout Up"?"v-green":d.orb && d.orb.state==="Breakout Down"?"v-red":"v-amber");
  document.getElementById("prevDay").textContent = d.prevHigh && d.prevLow ? `${d.prevHigh} / ${d.prevLow}` : "—";

  const greeks = [["Delta",d.atmCallDelta,d.atmPutDelta,"Directional exposure. ATM ≈ ±0.5."],["Gamma",d.gamma,d.gamma,"Convexity. Higher = faster premium move."],["Theta (daily)",d.thetaCall,d.thetaPut,"Time decay cost per day."],["Vega (per 1% IV)",d.vega,d.vega,"IV sensitivity."]];
  document.getElementById("greeksBody").innerHTML = greeks.map(r=>`<tr><td><strong>${r[0]}</strong></td><td class="v-blue">${r[1]}</td><td class="v-purple">${r[2]}</td><td style="color:var(--muted);font-size:12px">${r[3]}</td></tr>`).join("");

  const plan = buildPlan(d, ev);
  if (!plan){
    document.getElementById("action").textContent = "NO TRADE";
    document.getElementById("action").className = "v-amber";
    ["instrument","entry","stopLoss","target1","target2","target3","riskLot","spotSL","spotTargets","lots10k"].forEach(id=>document.getElementById(id).textContent = "—");
    document.getElementById("expMove").textContent = `±${d.expectedMove} (${d.expectedMovePct}%)`;
    document.getElementById("tradeNote").textContent = `Confluence ${ev.pct}% — below threshold. Wait for alignment.`;
  } else {
    const pfx = plan.entryPrefix || "", sfx = plan.unitSuffix || "";
    document.getElementById("action").textContent = plan.action;
    document.getElementById("action").className = plan.action.includes("BUY")?"v-green":"v-red";
    document.getElementById("instrument").textContent = plan.instrument;
    document.getElementById("entry").textContent = pfx+plan.entry+sfx;
    document.getElementById("stopLoss").textContent = pfx+plan.stopLoss+sfx;
    document.getElementById("target1").textContent = pfx+plan.target1+sfx;
    document.getElementById("target2").textContent = pfx+plan.target2+sfx;
    document.getElementById("target3").textContent = pfx+plan.target3+sfx;
    document.getElementById("riskLot").textContent = "₹"+plan.riskLot;
    document.getElementById("spotSL").textContent = plan.spotSL;
    document.getElementById("spotTargets").textContent = `${plan.spotT1} / ${plan.spotT2}`;
    document.getElementById("lots10k").textContent = plan.lots10k;
    document.getElementById("expMove").textContent = `±${d.expectedMove} (${d.expectedMovePct}%)`;
    if (plan.isFut) document.getElementById("tradeNote").textContent = `Futures SL=${plan.risk} pts (₹${plan.riskLot}/lot). After T1 hit, move SL to entry; after T2 hit, trail to T1. Exit before 15:10 IST.`;
    else document.getElementById("tradeNote").textContent = `Premium stop=${((plan.risk/plan.entry)*100).toFixed(1)}% of entry. After T1 hit, move SL to entry; after T2 hit, trail to T1. Exit before 15:10 IST.` + (d.dte<=1 ? " DTE≤1: extreme Theta decay — reduce size." : "");
  }
  document.getElementById("checklistBody").innerHTML = ev.checks.map((c,i)=>`<tr><td>${i+1}</td><td><strong>${c.name}</strong></td><td>${c.pass?'<span class="badge green">PASS</span>':'<span class="badge amber">FILTER</span>'}</td><td style="color:var(--muted)">${c.detail}</td></tr>`).join("");
  document.getElementById("sourceTag").textContent = "Source: " + (d.dataSource||"—") + " · " + (d.label||"") + (d.timestamp?" · " + new Date(d.timestamp).toLocaleTimeString():"");
}

function _gradeFromConf(c){ if (c>=75) return "A+"; if (c>=65) return "A"; if (c>=55) return "B"; return "C"; }
function _badgeForDir(d){ if (d==="BULL") return '<span class="badge green">BULL</span>'; if (d==="BEAR") return '<span class="badge red">BEAR</span>'; return '<span class="badge amber">NEUTRAL</span>'; }

function renderScanner(d){
  document.getElementById("normalGrid").style.display = "none";
  document.getElementById("scannerGrid").style.display = "";
  if (d.error && !d.candidates && !d.all_candidates){
    document.getElementById("scannerBanner").className = "signal-banner err";
    document.getElementById("scannerLabel").textContent = "SCAN ERROR";
    document.getElementById("scannerSub").textContent = d.error;
    document.getElementById("scannerBody").innerHTML = "";
    document.getElementById("scannerCount").textContent = "Error";
    return;
  }
  const allC = d.all_candidates || d.candidates || [];
  let view = allC.slice();
  if (scannerFilter === "BULL") view = view.filter(c=>c.direction === "BULL");
  else if (scannerFilter === "BEAR") view = view.filter(c=>c.direction === "BEAR");
  else if (scannerFilter === "A") view = view.filter(c=>c.confidence >= 65);
  else if (scannerFilter === "70pt") view = view.filter(c=>(c.point_potential||0) >= 70);
  const qc = (d.candidates || []).length;
  document.getElementById("scannerBanner").className = "signal-banner " + (qc>0 ? "bull" : "neutral");
  document.getElementById("scannerLabel").textContent = qc>0 ? `${qc} HIGH-PROBABILITY SETUPS (≥70 pts)` : "NO SETUP MEETS ≥70 PT THRESHOLD";
  document.getElementById("scannerSub").textContent = `Scanned ${d.scanned||0} stock futures · Viewing ${view.length} under filter "${scannerFilter}" · Next expiry ${d.next_expiry||"—"} (${d.next_expiry_dte||0} days)`;
  document.getElementById("scannerCount").textContent = `${view.length} / ${allC.length}`;
  document.getElementById("scannerCount").className = "badge " + (view.length>0?"green":"amber");
  document.getElementById("scannerUpdate").textContent = "Updated " + new Date().toLocaleTimeString();
  document.getElementById("scannerBody").innerHTML = view.length === 0 ? `<tr><td colspan="18" style="text-align:center;color:var(--muted);padding:18px">No candidates under current filter.</td></tr>` : view.map(c=>{
    const g = _gradeFromConf(c.confidence||0);
    const tc = `${c.supertrend_bull?"ST↑":"ST↓"} ${c.ema_bull?"E↑":"E↓"} ${c.macd_bull?"M↑":"M↓"}`;
    const rc = c.rsi>=55?"v-green":(c.rsi<=45?"v-red":"v-amber");
    const ac = c.adx>=20?"v-green":"v-amber";
    return `<tr><td><strong>${c.symbol}</strong></td><td style="color:var(--muted)">${c.sector}</td><td>${c.spot.toLocaleString()}</td><td>${_badgeForDir(c.direction)}</td><td class="v-blue">${c.entry.toLocaleString()}</td><td class="v-red">${c.stop_loss.toLocaleString()}</td><td class="v-green">${c.target1.toLocaleString()}</td><td class="v-green">${c.target2.toLocaleString()}</td><td><strong class="v-purple">${c.point_potential}</strong></td><td class="v-amber">${c.point_risk}</td><td><strong>${c.rr}</strong></td><td class="${rc}">${c.rsi}</td><td class="${ac}">${c.adx}</td><td style="font-size:11px">${tc}</td><td style="font-size:11px">${c.expiry} (${c.dte}d)</td><td style="font-size:11px">${c.lot_size}</td><td style="font-size:11px;color:var(--muted)">${c.pattern||"—"}</td><td><strong>${c.confidence}%</strong> · ${g}</td></tr>`;
  }).join("");
  const bulls = allC.filter(c=>c.direction==="BULL").slice(0,5);
  const bears = allC.filter(c=>c.direction==="BEAR").slice(0,5);
  const rt = (list, cc)=> list.length === 0 ? `<div style="color:var(--muted);font-size:12px;padding:10px 0">No qualifying setups</div>` : list.map(c=>`<div class="metric-row"><span class="metric-label"><strong>${c.symbol}</strong> · ${c.sector} · LTP ${c.spot.toLocaleString()}<br><span style="font-size:10px">${c.pattern||"—"}</span></span><span class="metric-value ${cc}" style="text-align:right">E ${c.entry.toLocaleString()} → T1 ${c.target1.toLocaleString()}<br><span style="font-size:11px">+${c.point_potential} pts · SL ${c.stop_loss.toLocaleString()} · ${c.confidence}%</span></span></div>`).join("");
  document.getElementById("topBull").innerHTML = rt(bulls, "v-green");
  document.getElementById("topBear").innerHTML = rt(bears, "v-red");
  document.getElementById("scannerNote").textContent = d.note || "";
}

async function refresh(){
  try {
    const res = await fetch(`/api/data?symbol=${currentSymbol}`, {cache:"no-store"});
    const data = await res.json();
    state = data;
    render();
  } catch (err){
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
  const r = Math.max(0, nextRefreshAt - Date.now());
  const m = Math.floor(r/60000), s = Math.floor((r%60000)/1000);
  document.getElementById("countdown").textContent = `Next refresh in ${m}:${String(s).padStart(2,"0")}`;
  if (r === 0) refresh();
}

refresh();
setInterval(tick, 1000);
</script>
</body></html>"""


class Handler(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        if self.path in ("/","/index.html"): self._html()
        elif self.path.startswith("/api/data"): self._data()
        elif self.path == "/api/health": self._json({"ok":True,"time":datetime.now().isoformat()})
        else: self.send_error(404)
    def _html(self):
        self.send_response(200); self.send_header("Content-Type","text/html; charset=utf-8")
        self.send_header("Cache-Control","no-store"); self.end_headers()
        self.wfile.write(HTML_PAGE.encode("utf-8"))
    def _data(self):
        qs = parse_qs(urlparse(self.path).query)
        inst = qs.get("symbol",["NIFTY"])[0].upper()
        if inst not in INSTRUMENTS: inst = "NIFTY"
        cache = get_cache(inst)
        with _cache_lock:
            age = time.time()-cache["ts"]
            if cache["data"] and age < CACHE_TTL: data = cache["data"]
            else:
                try:
                    data = build_instrument_data(inst)
                    cache["data"] = data; cache["ts"] = time.time()
                except Exception as e:
                    if cache["data"]:
                        data = dict(cache["data"]); data["error"] = str(e)
                    else: data = {"error":str(e),"instrument":inst}
        self._json(data)
    def _json(self, obj):
        body = json.dumps(obj).encode("utf-8")
        self.send_response(200); self.send_header("Content-Type","application/json")
        self.send_header("Cache-Control","no-store"); self.send_header("Access-Control-Allow-Origin","*")
        self.end_headers(); self.wfile.write(body)
    def log_message(self, fmt, *args): pass


def find_free_port():
    for p in range(*PORT_RANGE):
        try:
            s = socket.socket(); s.bind(("127.0.0.1", p)); s.close(); return p
        except OSError: continue
    return 7860


def main():
    env_port = os.environ.get("PORT")
    port = int(env_port) if env_port else find_free_port()
    url = f"http://127.0.0.1:{port}/"
    server = http.server.ThreadingHTTPServer(("0.0.0.0", port), Handler)
    print("="*60); print("  Multi-Instrument Options & Futures Dashboard"); print("="*60)
    print(f"  URL         : {url}")
    print("  Instruments : NIFTY, NSE FUTURES, BANKNIFTY, SENSEX, CRUDEOIL, NATURALGAS, STOCK FUTURES")
    print("  Lots        : NIFTY=65, BANKNIFTY=30, SENSEX=20/25, STOCK FUT expiry=last Tuesday")
    print("  Refresh     : every 5 minutes (auto)")
    print("="*60); print("  Press Ctrl+C to stop."); print()
    def open_browser():
        time.sleep(0.6)
        if not env_port:
            try: webbrowser.get("chrome").open(url)
            except Exception:
                try: webbrowser.open(url)
                except Exception: pass
    threading.Thread(target=open_browser, daemon=True).start()
    try: server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down..."); server.shutdown()

if __name__ == "__main__":
    main()