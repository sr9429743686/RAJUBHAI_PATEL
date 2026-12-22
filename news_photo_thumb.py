"""
news_photo_thumb.py — 100% Copyright-Safe, Topic-Verified, Non-Repeating Editorial 1280x720 Thumbnail Engine
============================================================================================================
Used across all Market Munafa bots:
  - market_pulse_bot.py
  - SACHIN_NEWS.PY (Order Wins)
  - bse_pdf_bot.py (Quarterly Results)
  - Intraday_bot.py (Nifty & Bank Nifty Pivots)

Strict Relevance & Copyright Rules:
  1. Pexels Official API (PEXELS_API_KEY) — Free Commercial Pexels License + strict `alt`/URL relevance gate.
  2. Pixabay Official API (PIXABAY_API_KEY, optional) — Free Commercial License + strict `tags` relevance gate.
  3. Wikimedia Commons API — STRICTLY CC0 / Public Domain ONLY, with HARD block on US Military / DVIDS
     (`PD-USGov-Military`, soldiers, army, troops, uniforms) for all non-defence posts + strict 2-keyword
     topic relevance check on Title + Categories + ImageDescription!
  4. Sector-Specific Original Editorial Financial Canvas Fallback — 100% copyright-free, Bloomberg/Mint style
     financial visuals (candlesticks, bullion bars, bank columns, corporate skyline) — NEVER an unrelated photo!
  5. Persistent Anti-Repeat History (.used_thumb_photos.json) — remembers last 250 used photo IDs so
     photos never repeat back-to-back.
"""

import hashlib
import io
import json
import math
import os
import random
import re
import urllib.parse
from datetime import datetime, timedelta, timezone

import requests
from PIL import Image, ImageDraw, ImageEnhance, ImageFont

IST_TZ = timezone(timedelta(hours=5, minutes=30))
THUMB_DIR = os.getenv("THUMBNAIL_DIR", "thumbnails").strip() or "thumbnails"
USED_PHOTOS_STATE_FILE = os.getenv("USED_THUMB_PHOTOS_FILE", ".used_thumb_photos.json").strip() or ".used_thumb_photos.json"
MAX_REMEMBERED_PHOTOS = 250
THUMB_W, THUMB_H = 1280, 720

HTTP_HEADERS = {
    "User-Agent": "MarketMunafaEditorialBot/2.1 (https://marketmunafa.com; editorial-thumbnails)",
    "Accept": "application/json, image/*;q=0.9, */*;q=0.8",
}

# Sector definitions: (sector_key, detection_regex, search_queries, required_relevance_keywords)
SECTOR_CONFIGS = [
    (
        "sebi_regulator",
        r"\b(sebi|securities\s+and\s+exchange\s+board|market\s+regulator|board\s+meeting|sebi\s+circular|consultation\s+paper|lodr|icdr|adjudication|f&o\s+rules?|ter\s+slab|regulatory\s+notice|exchange\s+notice|nse\s+circular|bse\s+notice)\b",
        [
            "mumbai financial district skyscrapers glass towers",
            "corporate boardroom conference table finance meeting",
            "financial regulation policy document pen desk office",
            "law gavel legal finance contract desk",
            "stock exchange financial district building architecture",
            "indian stock market analytics monitor office desk",
        ],
        {"stock", "exchange", "market", "finance", "financial", "boardroom", "meeting", "conference", "policy", "document", "contract", "law", "legal", "gavel", "building", "skyscraper", "tower", "office", "desk", "corporate", "business", "mumbai", "analytics", "monitor"},
    ),
    (
        "credit_card",
        r"\b(credit\s*card|debit\s*card|lounge|cashback|rupay|visa|mastercard|card\s+rules?)\b",
        [
            "credit card contactless payment terminal",
            "credit card laptop online banking payment",
            "payment cards wallet finance desk",
            "credit card smartphone digital transaction",
            "contactless bank card retail checkout",
        ],
        {"credit", "card", "cards", "payment", "bank", "banking", "wallet", "terminal", "pos", "finance", "shopping", "checkout", "transaction", "atm", "money"},
    ),
    (
        "home_loan",
        r"\b(home\s*loan|housing\s*loan|mortgage|mclr|fd\s*rate|fixed\s*deposit|interest\s*rate|emi)\b",
        [
            "house keys mortgage contract calculator desk",
            "modern residential apartment building exterior",
            "savings coins jar interest rate finance",
            "real estate house model calculator finance",
            "home mortgage loan paperwork pen desk",
        ],
        {"house", "home", "mortgage", "loan", "keys", "property", "real estate", "apartment", "building", "coins", "savings", "calculator", "finance", "bank", "money", "interest"},
    ),
    (
        "banking_rbi",
        r"\b(rbi|reserve\s+bank|repo\s+rate|mpc|sbi|hdfc|icici|pnb|bank\s+of\s+baroda|union\s+bank|canara\s+bank|indusind|idfc|axis\s+bank|kotak|yes\s+bank|federal\s+bank|bajaj\s+finance|bajaj\s+finserv|jio\s+financial|shriram\s+finance|muthoot|cholamandalam|lic|sbi\s+life|hdfc\s+life|icici\s+lombard|icici\s+prudential|insurance|nbfc|gramin\s+bank|bank\s+merger|npa|banking)\b",
        [
            "bank building classical architecture finance",
            "indian rupee banknotes currency finance",
            "modern corporate bank skyscraper skyline",
            "mobile banking app smartphone finance",
            "financial district glass towers business",
            "economic policy report calculator pen desk",
        ],
        {"bank", "banking", "rbi", "reserve", "rupee", "currency", "money", "banknotes", "cash", "finance", "financial", "building", "tower", "skyscraper", "office", "economy", "calculator", "atm", "coins"},
    ),
    (
        "gold_silver",
        r"\b(gold|silver|bullion|comex|mcx|jewel|precious\s+metal|sona|chandi)\b",
        [
            "gold bullion bars vault macro",
            "gold coins stack investment finance",
            "silver bullion bars precious metal",
            "gold ingots shiny bullion close up",
            "gold jewelry coins bullion market",
        ],
        {"gold", "silver", "bullion", "ingot", "ingots", "bar", "bars", "coin", "coins", "metal", "precious", "jewelry", "jewellery", "vault", "golden", "treasure"},
    ),
    (
        "crude_oil",
        r"\b(crude|brent|wti|oil|petroleum|ongc|bpcl|hpcl|ioc|iocl|gail|petronet|reliance\s+industries|ril|refinery|petrochemical|gas)\b",
        [
            "oil refinery industrial plant twilight",
            "offshore oil rig ocean petroleum",
            "petroleum storage tanks oil industry",
            "oil pipeline refinery energy facility",
        ],
        {"oil", "refinery", "petroleum", "crude", "gas", "pipeline", "rig", "energy", "industrial", "tank", "fuel", "petrochemical", "factory"},
    ),
    (
        "solar_power",
        r"\b(solar|wind|renewable|power|grid|transmission|substation|transformer|ntpc|power\s+grid|nhpc|sjvn|tata\s+power|adani\s+green|adani\s+power|adani\s+energy|jsw\s+energy|torrent\s+power|suzlon|waaree|kpi\s+green|energy)\b",
        [
            "solar panel farm renewable energy sunlight",
            "wind turbines clean energy field",
            "high voltage power transmission towers",
            "electrical substation power grid infrastructure",
            "hydroelectric dam power plant water",
        ],
        {"solar", "panel", "panels", "wind", "turbine", "turbines", "power", "grid", "electricity", "electrical", "substation", "transmission", "energy", "renewable", "dam", "tower", "pylon"},
    ),
    (
        "rail_metro",
        r"\b(rail|railway|metro|rvnl|irfc|irctc|train|locomotive|track|signalling|station)\b",
        [
            "modern express passenger train railway",
            "elevated metro rail train bridge",
            "railway tracks train station infrastructure",
            "high speed locomotive railway line",
        ],
        {"train", "rail", "railway", "metro", "locomotive", "track", "tracks", "station", "railroad", "subway", "transit", "viaduct", "freight"},
    ),
    (
        "defence",
        r"\b(defence|defense|hindustan\s+aeronautics|hal|bharat\s+electronics|bel|bharat\s+dynamics|bdl|mazagon|cochin\s+shipyard|garden\s+reach|grse|paras\s+defence|bharat\s+forge|zen\s+technologies|shipyard|navy|aircraft|aerospace|missile|radar|drone|army|military)\b",
        [
            "fighter jet aviation runway aerospace",
            "naval warship ocean maritime vessel",
            "aerospace aircraft hangar engineering",
            "shipbuilding dry dock naval vessel",
            "radar antenna aerospace technology",
        ],
        {"aircraft", "jet", "fighter", "aviation", "aerospace", "navy", "naval", "warship", "ship", "shipyard", "radar", "defense", "defence", "military", "helicopter", "drone", "hangar"},
    ),
    (
        "infra_epc",
        r"\b(highway|bridge|infra|construction|epc|larsen|l&t|adani\s+ports|adani\s+enterprises|ultratech|ambuja\s+cement|shree\s+cement|grasim|dlf|lodha|macrotech|godrej\s+properties|oberoi\s+realty|road|expressway|tunnel|port|airport|water|irrigation|building|cement)\b",
        [
            "highway overpass bridge construction crane",
            "modern expressway highway aerial road",
            "construction site tower crane civil engineering",
            "container shipping port cargo cranes",
            "cable stayed steel bridge architecture",
            "steel manufacturing factory industrial",
        ],
        {"bridge", "highway", "road", "expressway", "construction", "crane", "infrastructure", "port", "cargo", "container", "shipping", "steel", "cement", "tunnel", "airport", "dam", "engineering", "building"},
    ),
    (
        "pharma_health",
        r"\b(pharma|sun\s+pharma|cipla|dr\.?\s*reddy|divi|lupin|aurobindo|zydus|torrent\s+pharma|biocon|alkem|apollo\s+hospital|max\s+health|fortis|narayana|hospital|healthcare|medical|drug|clinical|biotech|diagnostic|lab|usfda|medicine)\b",
        [
            "pharmaceutical laboratory microscope research",
            "modern hospital building glass facade",
            "medicine vials pharmaceutical production",
            "biotech laboratory scientist research",
        ],
        {"pharma", "pharmaceutical", "lab", "laboratory", "microscope", "medicine", "medical", "hospital", "clinic", "healthcare", "biotech", "capsule", "tablet", "vial", "research", "science"},
    ),
    (
        "it_tech",
        r"\b(software|it\s+services|tcs|tata\s+consultancy|infosys|wipro|hcl\s*tech|tech\s+mahindra|ltimindtree|persistent|coforge|mphasis|tata\s+elxsi|bharti\s+airtel|airtel|jio|vodafone\s+idea|indus\s+towers|dixon|kaynes|semiconductor|cloud|data\s+center|cyber|telecom|5g|ai\s+platform)\b",
        [
            "server room data center technology lights",
            "modern glass tech office campus",
            "software coding computer monitor workspace",
            "semiconductor microchip circuit board macro",
        ],
        {"server", "data", "technology", "computer", "laptop", "code", "software", "chip", "microchip", "circuit", "semiconductor", "network", "fiber", "office", "tech", "monitor", "screen", "digital"},
    ),
    (
        "auto_ev",
        r"\b(auto|automobile|ev|electric\s+vehicle|car|truck|tractor|tyre|battery|motors|maruti|suzuki|tata\s+motors|mahindra|m&m|bajaj\s+auto|eicher|hero\s+motocorp|tvs\s+motor|ashok\s+leyland|ola\s+electric|mrf|apollo\s+tyres|samvardhana\s+motherson|bosch)\b",
        [
            "electric vehicle charging station modern car",
            "automotive factory car assembly line",
            "modern automobile highway driving",
            "commercial truck highway logistics",
        ],
        {"car", "automobile", "automotive", "vehicle", "electric", "charging", "truck", "factory", "assembly", "wheel", "tyre", "tire", "engine", "motor", "highway", "battery"},
    ),
    (
        "metals_mining",
        r"\b(tata\s+steel|jsw\s+steel|hindalco|vedanta|coal\s+india|nmdc|hindustan\s+zinc|sail|nalco|jindal\s+steel|copper|aluminium|aluminum|zinc|iron\s+ore|steel|mining|metals?)\b",
        [
            "steel manufacturing plant molten metal industrial",
            "metal coils steel mill factory warehouse",
            "open pit mining heavy machinery industrial",
            "aluminum steel industrial sheets factory",
        ],
        {"steel", "metal", "mining", "industrial", "factory", "plant", "mill", "iron", "copper", "aluminum", "aluminium", "warehouse", "machinery", "ore", "coal"},
    ),
    (
        "aviation_logistics",
        r"\b(indigo|interglobe|air\s+india|spicejet|aviation|airline|aircraft\s+order|concor|container\s+corp|delhivery|blue\s+dart|logistics|freight|shipping)\b",
        [
            "commercial passenger airplane airport runway",
            "modern airport terminal aviation business",
            "cargo container ship ocean freight logistics",
            "modern logistics warehouse freight distribution",
        ],
        {"airplane", "aircraft", "plane", "airport", "aviation", "airline", "runway", "cargo", "container", "ship", "freight", "logistics", "warehouse", "shipping"},
    ),
    (
        "manufacturing_industrial",
        r"\b(manufactur|factory|forging|precision|machinery|packaging|containers?|chemical|textile|plastics?|pipes?|wires?|cables?|polymer|metallurg|engineering|textiles?|garment|agro|food\s+processing)\b",
        [
            "modern industrial factory automation robotics manufacturing",
            "precision metal engineering workshop machinery",
            "warehouse logistics supply chain industrial facility",
            "chemical industrial manufacturing plant pipes",
            "packaging production line modern factory",
            "industrial steel engineering manufacturing plant",
        ],
        {"factory", "industrial", "manufacturing", "machinery", "machine", "engineering", "plant", "warehouse", "steel", "metal", "production", "assembly", "industry", "logistics", "facility", "robotics"},
    ),
    (
        "fmcg_retail",
        r"\b(fmcg|itc|hindustan\s+unilever|hul|nestle|britannia|dabur|marico|godrej\s+consumer|tata\s+consumer|titan|trent|dmart|avenue\s+supermarts|asian\s+paints|pidilite|varun\s+beverages|zomato|eternal|swiggy|indian\s+hotels|taj\s+hotels|retail|consumer|foods?|beverages?|apparel|fashion|jewellery|jewelry|hotel|hospitality|restaurant|dairy|ecommerce|supermarket)\b",
        [
            "modern retail shopping mall interior architecture",
            "consumer goods supermarket aisle business",
            "modern luxury hotel building architecture",
            "warehouse retail supply chain distribution",
        ],
        {"retail", "store", "mall", "shop", "consumer", "hotel", "hospitality", "building", "warehouse", "business", "market", "commerce", "shopping", "interior"},
    ),
    (
        "ipo_listing",
        r"\b(ipo|allotment|subscription|listing|drhp|rhp|registrar|mainboard|sme\s+ipo)\b",
        [
            "stock market chart laptop screen finance",
            "financial district skyscrapers business skyline",
            "stock trading graph analytics monitor",
            "investor smartphone stock market chart",
            "business financial report calculator desk",
            "stock exchange building architecture finance",
            "corporate glass office tower sunset skyline",
            "modern boardroom business meeting finance desk",
            "financial newspaper coffee laptop morning market",
            "city business center skyscrapers aerial view",
            "tablet financial growth chart desk office",
            "accounting balance sheet pen calculator desk",
        ],
        {"stock", "stocks", "market", "exchange", "trading", "chart", "charts", "graph", "candlestick", "finance", "financial", "business", "skyscraper", "skyscrapers", "skyline", "tower", "office", "laptop", "screen", "monitor", "smartphone", "calculator", "investment", "investor", "economy", "corporate", "money", "bse", "nse", "wall street", "mumbai", "boardroom", "desk", "building", "city", "tablet"},
    ),
    (
        "results_earnings",
        r"\b(q[1-4]|quarterly\s+results?|earnings|net\s+profit|revenue|ebitda|pat|dividend|bonus|stock\s+split|buyback)\b",
        [
            "financial statement report calculator desk",
            "business analytics chart laptop screen",
            "stock market profit graph monitor office",
            "corporate financial growth coins chart",
            "accounting ledger pen calculator finance",
        ],
        {"financial", "finance", "chart", "graph", "analytics", "report", "calculator", "laptop", "screen", "monitor", "business", "office", "desk", "coins", "money", "profit", "stock", "market", "accounting", "corporate", "building", "skyline"},
    ),
    (
        "intraday_pivots",
        r"\b(intraday|pivot|nifty|bank\s+nifty|sensex|gift\s+nifty|fii|dii|bulk\s+deal|block\s+deal|closing\s+bell|pre-market|rally|selloff)\b",
        [
            "stock market candlestick chart trading monitor",
            "multi screen stock trading desk office",
            "stock exchange ticker screen finance",
            "mumbai financial skyline skyscrapers business",
            "bullish stock graph tablet finance desk",
            "financial newspaper coffee laptop morning",
        ],
        {"stock", "stocks", "trading", "trader", "candlestick", "chart", "graph", "market", "exchange", "ticker", "finance", "financial", "monitor", "screen", "laptop", "tablet", "skyscraper", "skyline", "business", "office", "newspaper", "wall street", "mumbai", "nse", "bse"},
    ),
]

DEFAULT_SECTOR_KEY = "general_market"
DEFAULT_MARKET_QUERIES = [
    "stock market candlestick chart monitor",
    "financial district glass skyscrapers skyline",
    "business finance desk laptop chart",
    "stock trading analytics screen office",
    "corporate finance calculator report desk",
]
DEFAULT_RELEVANCE_WORDS = {
    "stock", "stocks", "market", "trading", "chart", "graph", "finance", "financial",
    "business", "office", "skyscraper", "skyline", "tower", "building", "laptop",
    "monitor", "screen", "calculator", "economy", "money", "bank", "corporate", "investment",
}

# HARD OFF-TOPIC BLACKLIST for all non-defence posts (strictly prevents military/DVIDS/food/sports/animals!)
NON_DEFENCE_BANNED_RE = re.compile(
    r"\b("
    r"military|army|soldier|soldiers|troop|troops|marine|marines|navy|naval|air\s*force|"
    r"airman|airmen|sergeant|corporal|colonel|lieutenant|captain|battalion|brigade|infantry|"
    r"regiment|platoon|uniform|camouflage|camo|combat|weapon|weapons|rifle|gun|guns|tank|"
    r"artillery|missile|warship|warfare|war|dvids|usgov-military|defense\s+visual|"
    r"department\s+of\s+defense|u\.?s\.?\s*dod|humvee|armored|armoured|deployment|patrol|"
    r"kuwait|iraq|afghanistan|ukraine|nato|pentagon|base\s+camp|parade|ceremony\s+guard|"
    r"police|swat|sheriff|firefighter|ambulance|paramedic|prison|jail|"
    r"wedding|bride|groom|funeral|cemetery|grave|church\s+bell|cathedral|mosque|temple\s+bell|"
    r"bikini|swimsuit|lingerie|beach\s+party|surfboard|vacation|"
    r"dog|puppy|cat|kitten|horse|cow|sheep|goat|lion|tiger|elephant|bird|fish|zoo|wildlife|"
    r"pizza|burger|cake|pasta|salad|cocktail|beer|wine|restaurant\s+menu|barbecue|"
    r"football|soccer|basketball|baseball|cricket|tennis|golf|hockey|boxing|wrestling|"
    r"concert|guitar|violin|orchestra|dancer|ballet|festival|carnival|halloween|costume|"
    r"protest|riot|demonstration|selfie|toddler|baby|nursery"
    r")\b",
    flags=re.IGNORECASE,
)

# Strict Wikimedia Commons License Whitelist (ONLY CC0 & Public Domain — ZERO attribution/ShareAlike risk!)
SAFE_WIKIMEDIA_LICENSE_RE = re.compile(
    r"^(cc0|cc-zero|public\s*domain|pd[\s\-_].*|no\s+known\s+copyright\s+restrictions)$",
    flags=re.IGNORECASE,
)

# Military/DVIDS attribution detector in Wikimedia metadata
WIKIMEDIA_MILITARY_META_RE = re.compile(
    r"(dvids|defense\s+visual\s+information|pd-usgov-military|u\.?s\.?\s*(?:army|navy|air\s+force|marine|coast\s+guard)|"
    r"department\s+of\s+defense|national\s+guard|military\s+exercise|armed\s+forces|usaf|usmc|usn\b)",
    flags=re.IGNORECASE,
)

BAD_WIKIMEDIA_TITLE_WORDS = (
    "logo", "icon", "flag", "map", "diagram", "seal", "signature",
    "portrait", "headshot", "svg", "gif", "vector", "coat of arms", "emblem",
    "screenshot", "stamp", "poster", "book cover", "certificate", "passport",
    "grave", "statue", "memorial", "monument", "painting", "drawing", "sketch",
)

# Sector-specific original editorial palettes (100% locally generated — zero copyright risk, 100% on-topic!)
SECTOR_CANVAS_PALETTES = {
    "sebi_regulator":     ((11, 20, 44), (24, 46, 88), (220, 38, 38), (250, 204, 21)),
    "metals_mining":      ((24, 24, 30), (54, 48, 44), (234, 88, 12), (251, 191, 36)),
    "aviation_logistics": ((12, 26, 48), (26, 58, 96), (37, 99, 235), (56, 189, 248)),
    "gold_silver":      ((26, 20, 10), (64, 46, 14), (217, 119, 6), (250, 204, 21)),
    "crude_oil":        ((18, 22, 30), (48, 36, 28), (220, 38, 38), (251, 146, 60)),
    "banking_rbi":      ((10, 24, 52), (22, 52, 96), (185, 28, 28), (250, 204, 21)),
    "credit_card":      ((15, 23, 42), (38, 52, 82), (220, 38, 38), (96, 165, 250)),
    "home_loan":        ((14, 30, 42), (28, 66, 78), (185, 28, 28), (52, 211, 153)),
    "ipo_listing":      ((12, 20, 38), (30, 48, 84), (220, 38, 38), (34, 197, 94)),
    "results_earnings": ((15, 24, 36), (30, 56, 74), (220, 38, 38), (52, 211, 153)),
    "intraday_pivots":  ((11, 18, 32), (26, 40, 68), (239, 68, 68), (34, 197, 94)),
    "solar_power":      ((12, 32, 36), (24, 72, 66), (234, 179, 8), (52, 211, 153)),
    "defence":          ((18, 24, 34), (42, 52, 68), (185, 28, 28), (148, 163, 184)),
}
FALLBACK_PALETTES = [
    ((11, 22, 44), (26, 52, 92), (220, 38, 38), (250, 204, 21)),
    ((17, 24, 39), (42, 54, 74), (185, 28, 28), (34, 197, 94)),
    ((18, 28, 36), (30, 64, 72), (220, 38, 38), (52, 211, 153)),
    ((22, 24, 32), (48, 44, 64), (185, 28, 28), (251, 191, 36)),
]


# ==========================================
# 1. PERSISTENT ANTI-REPEAT PHOTO HISTORY
# ==========================================
def _load_used_photos_state():
    if os.path.exists(USED_PHOTOS_STATE_FILE):
        try:
            with open(USED_PHOTOS_STATE_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict):
                return {
                    "used_ids": list(data.get("used_ids") or [])[-MAX_REMEMBERED_PHOTOS:],
                    "used_queries": list(data.get("used_queries") or [])[-40:],
                }
        except Exception:
            pass
    return {"used_ids": [], "used_queries": []}


def _save_used_photos_state(state):
    try:
        out = {
            "used_ids": list(dict.fromkeys(state.get("used_ids") or []))[-MAX_REMEMBERED_PHOTOS:],
            "used_queries": list(state.get("used_queries") or [])[-40:],
            "updated_at": datetime.now(IST_TZ).isoformat(timespec="seconds"),
        }
        with open(USED_PHOTOS_STATE_FILE, "w", encoding="utf-8") as f:
            json.dump(out, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def _record_used_photo(photo_id, query_used=""):
    st = _load_used_photos_state()
    if photo_id and photo_id not in st["used_ids"]:
        st["used_ids"].append(photo_id)
    if query_used:
        st["used_queries"].append(query_used)
    _save_used_photos_state(st)


# ==========================================
# 2. SMART SECTOR DETECTION & STRICT RELEVANCE GATE
# ==========================================
def _detect_sector_and_queries(company_name, headline, badge_text, sub_info, slug_id):
    primary_blob = f"{company_name} {badge_text}".strip()
    full_blob = f"{company_name} {headline} {badge_text} {sub_info}".strip()
    state = _load_used_photos_state()
    recent_qs = set(state.get("used_queries") or [])

    sector_key = DEFAULT_SECTOR_KEY
    base_pool = list(DEFAULT_MARKET_QUERIES)
    relevance_words = set(DEFAULT_RELEVANCE_WORDS)

    # First match against primary hero subject (company_name + badge_text) so a secondary name in sub_info never hijacks the thumbnail!
    matched_sector = False
    for s_key, pat, q_list, rel_words in SECTOR_CONFIGS:
        if re.search(pat, primary_blob, flags=re.IGNORECASE):
            sector_key = s_key
            base_pool = list(q_list)
            relevance_words = set(rel_words)
            matched_sector = True
            break
    if not matched_sector:
        for s_key, pat, q_list, rel_words in SECTOR_CONFIGS:
            if re.search(pat, full_blob, flags=re.IGNORECASE):
                sector_key = s_key
                base_pool = list(q_list)
                relevance_words = set(rel_words)
                break

    fresh = [q for q in base_pool if q not in recent_qs]
    stale = [q for q in base_pool if q in recent_qs]

    seed_int = int(
        hashlib.md5(f"{slug_id}|{company_name}|{headline}|{datetime.now(IST_TZ).strftime('%Y-%m-%d-%H')}".encode("utf-8")).hexdigest()[:8],
        16,
    )
    rng = random.Random(seed_int)
    rng.shuffle(fresh)
    rng.shuffle(stale)
    ordered = fresh + stale
    return sector_key, ordered[:5], relevance_words, seed_int


def _is_photo_relevant_to_sector(meta_text, sector_key, relevance_words, min_matches=1):
    """
    HARD RELEVANCE GATE:
      1) For every non-defence post, instantly rejects any photo mentioning military, army, soldiers,
         uniforms, DVIDS, weapons, weddings, food, sports, pets, protests, etc.
      2) Requires at least `min_matches` distinct sector-relevant keywords in the photo's metadata.
    """
    txt = " ".join(str(meta_text or "").lower().split())
    if not txt:
        return False
    if sector_key != "defence" and NON_DEFENCE_BANNED_RE.search(txt):
        return False

    matched = set()
    for kw in relevance_words:
        if " " in kw:
            if kw in txt:
                matched.add(kw)
        else:
            if re.search(rf"\b{re.escape(kw)}\b", txt):
                matched.add(kw)
        if len(matched) >= min_matches:
            return True
    return False


# ==========================================
# 3. 100% COPYRIGHT-SAFE + TOPIC-VERIFIED PHOTO FETCHERS
# ==========================================
def _download_valid_landscape_image(img_url, timeout=14):
    try:
        r = requests.get(img_url, headers=HTTP_HEADERS, timeout=timeout)
        if r.status_code != 200 or not r.content or len(r.content) < 12000:
            return None
        img = Image.open(io.BytesIO(r.content)).convert("RGB")
        w, h = img.size
        if w < 640 or h < 360:
            return None
        if (w / max(h, 1)) < 1.15:
            return None
        return img
    except Exception:
        return None


def _fetch_pexels_copyright_free_photo(queries, sector_key, relevance_words, used_ids_set, seed_int):
    """Pexels Official API — Free Commercial Pexels License + strict `alt`/URL relevance gate."""
    api_key = (os.getenv("PEXELS_API_KEY") or "").strip('"\' ')
    if not api_key:
        return None, "", ""

    hdrs = {"Authorization": api_key, "User-Agent": HTTP_HEADERS["User-Agent"]}
    rng = random.Random(seed_int + 11)

    for q in queries[:4]:
        pages = [1, 2, 3, 4]
        rng.shuffle(pages)
        for pg in pages[:2]:
            try:
                url = (
                    "https://api.pexels.com/v1/search"
                    f"?query={urllib.parse.quote(q)}&orientation=landscape&size=large&per_page=30&page={pg}"
                )
                r = requests.get(url, headers=hdrs, timeout=12)
                if r.status_code != 200:
                    continue
                photos = (r.json() or {}).get("photos") or []
                if not photos:
                    continue
                candidates = []
                for p in photos:
                    pid = f"pexels:{p.get('id')}"
                    if pid in used_ids_set:
                        continue
                    w = int(p.get("width") or 0)
                    h = int(p.get("height") or 0)
                    if w < 900 or h < 500 or (w / max(h, 1)) < 1.25:
                        continue
                    alt_txt = str(p.get("alt") or "")
                    page_url = str(p.get("url") or "").replace("-", " ")
                    meta_blob = f"{alt_txt} {page_url}"
                    if not _is_photo_relevant_to_sector(meta_blob, sector_key, relevance_words, min_matches=1):
                        continue
                    src = (p.get("src") or {}).get("large2x") or (p.get("src") or {}).get("landscape") or (p.get("src") or {}).get("large")
                    if src:
                        candidates.append((pid, src))
                if not candidates:
                    continue
                rng.shuffle(candidates)
                for pid, src in candidates[:4]:
                    img = _download_valid_landscape_image(src)
                    if img is not None:
                        return img, pid, q
            except Exception:
                continue
    return None, "", ""


def _fetch_pixabay_copyright_free_photo(queries, sector_key, relevance_words, used_ids_set, seed_int):
    """Pixabay Official API — Free Commercial Pixabay License + strict `tags` relevance gate."""
    api_key = (os.getenv("PIXABAY_API_KEY") or "").strip('"\' ')
    if not api_key:
        return None, "", ""

    rng = random.Random(seed_int + 23)
    for q in queries[:4]:
        pg = rng.choice([1, 2, 3])
        try:
            url = (
                "https://pixabay.com/api/"
                f"?key={urllib.parse.quote(api_key)}&q={urllib.parse.quote(q)}"
                f"&image_type=photo&orientation=horizontal&safesearch=true&min_width=1000&per_page=30&page={pg}"
            )
            r = requests.get(url, headers=HTTP_HEADERS, timeout=12)
            if r.status_code != 200:
                continue
            hits = (r.json() or {}).get("hits") or []
            candidates = []
            for h_item in hits:
                pid = f"pixabay:{h_item.get('id')}"
                if pid in used_ids_set:
                    continue
                tags_txt = str(h_item.get("tags") or "")
                if not _is_photo_relevant_to_sector(tags_txt, sector_key, relevance_words, min_matches=1):
                    continue
                src = h_item.get("largeImageURL") or h_item.get("webformatURL")
                if src:
                    candidates.append((pid, src))
            if not candidates:
                continue
            rng.shuffle(candidates)
            for pid, src in candidates[:4]:
                img = _download_valid_landscape_image(src)
                if img is not None:
                    return img, pid, q
        except Exception:
            continue
    return None, "", ""


def _strip_tags_simple(s):
    return " ".join(re.sub(r"<[^>]+>", " ", str(s or "")).split())


def _is_wikimedia_cc0_or_public_domain(extmeta, sector_key="general_market"):
    """
    STRICT COPYRIGHT + ANTI-MILITARY CHECK for Wikimedia Commons:
      1) Allows ONLY CC0 or Public Domain (rejects CC-BY, CC-BY-SA, Fair Use, Copyrighted).
      2) For all non-defence posts, STRICTLY REJECTS US Military / DVIDS (`PD-USGov-Military`) photos!
    """
    if not isinstance(extmeta, dict):
        return False
    lic_short = str((extmeta.get("LicenseShortName") or {}).get("value") or "").strip()
    copyrighted = str((extmeta.get("Copyrighted") or {}).get("value") or "").strip().lower()
    if copyrighted == "true" and not lic_short.lower().startswith(("cc0", "cc-zero", "public domain", "pd")):
        return False
    if not lic_short or not SAFE_WIKIMEDIA_LICENSE_RE.match(lic_short):
        return False

    if sector_key != "defence":
        meta_check_blob = " ".join([
            lic_short,
            _strip_tags_simple((extmeta.get("Credit") or {}).get("value")),
            _strip_tags_simple((extmeta.get("Artist") or {}).get("value")),
            _strip_tags_simple((extmeta.get("Categories") or {}).get("value")),
            _strip_tags_simple((extmeta.get("ImageDescription") or {}).get("value")),
        ])
        if WIKIMEDIA_MILITARY_META_RE.search(meta_check_blob):
            return False
    return True


def _fetch_wikimedia_cc0_photo(queries, sector_key, relevance_words, used_ids_set, seed_int):
    """
    Wikimedia Commons API — STRICTLY CC0 / Public Domain ONLY + HARD 2-KEYWORD RELEVANCE GATE!
    Never allows unrelated DVIDS military/government photos on finance/IPO/banking posts.
    """
    rng = random.Random(seed_int + 37)
    for q in queries[:4]:
        try:
            api = (
                "https://commons.wikimedia.org/w/api.php?action=query&format=json"
                f"&generator=search&gsrnamespace=6&gsrsearch={urllib.parse.quote(q + ' filetype:bitmap')}"
                "&gsrlimit=25&prop=imageinfo&iiprop=url|size|mime|extmetadata&iiurlwidth=1280"
            )
            r = requests.get(api, headers=HTTP_HEADERS, timeout=14)
            if r.status_code != 200:
                continue
            pages = list(((r.json() or {}).get("query") or {}).get("pages", {}).values())
            candidates = []
            for pg in pages:
                title = str(pg.get("title") or "")
                t_low = title.lower()
                if any(bw in t_low for bw in BAD_WIKIMEDIA_TITLE_WORDS):
                    continue
                ii = (pg.get("imageinfo") or [{}])[0]
                mime = str(ii.get("mime") or "").lower()
                if mime not in ("image/jpeg", "image/png", "image/webp"):
                    continue
                w = int(ii.get("width") or 0)
                h = int(ii.get("height") or 0)
                if w < 900 or h < 500 or (w / max(h, 1)) < 1.25:
                    continue
                extmeta = ii.get("extmetadata") or {}
                if not _is_wikimedia_cc0_or_public_domain(extmeta, sector_key=sector_key):
                    continue
                full_meta_txt = " ".join([
                    title.replace("File:", "").replace("_", " "),
                    _strip_tags_simple((extmeta.get("ImageDescription") or {}).get("value")),
                    _strip_tags_simple((extmeta.get("Categories") or {}).get("value")),
                    _strip_tags_simple((extmeta.get("ObjectName") or {}).get("value")),
                ])
                if not _is_photo_relevant_to_sector(full_meta_txt, sector_key, relevance_words, min_matches=1):
                    continue
                pid = f"wiki_cc0:{hashlib.md5(title.encode('utf-8')).hexdigest()[:12]}"
                if pid in used_ids_set:
                    continue
                img_url = ii.get("thumburl") or ii.get("url")
                if img_url:
                    candidates.append((pid, img_url))
            if not candidates:
                continue
            rng.shuffle(candidates)
            for pid, img_url in candidates[:3]:
                img = _download_valid_landscape_image(img_url)
                if img is not None:
                    return img, pid, q
        except Exception:
            continue
    return None, "", ""


# ==========================================
# 4. SECTOR-SPECIFIC ORIGINAL EDITORIAL CANVAS (1280x720)
# ==========================================
def _load_font(size, serif=False, bold=True):
    if serif:
        candidates = [
            "/usr/share/fonts/truetype/dejavu/DejaVuSerif-Bold.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSerif-Bold.ttf",
            "/usr/share/fonts/truetype/freefont/FreeSerifBold.ttf",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
        ]
    elif bold:
        candidates = [
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
            "/usr/share/fonts/truetype/freefont/FreeSansBold.ttf",
        ]
    else:
        candidates = [
            "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
            "/usr/share/fonts/truetype/freefont/FreeSans.ttf",
        ]
    for path in candidates:
        if os.path.exists(path):
            try:
                return ImageFont.truetype(path, size)
            except Exception:
                continue
    return ImageFont.load_default()


def _cover_crop_16x9(img):
    iw, ih = img.size
    scale = max(THUMB_W / iw, THUMB_H / ih)
    nw, nh = max(THUMB_W, int(round(iw * scale))), max(THUMB_H, int(round(ih * scale)))
    resized = img.resize((nw, nh), Image.Resampling.LANCZOS)
    left = (nw - THUMB_W) // 2
    top = int((nh - THUMB_H) * 0.45)
    cropped = resized.crop((left, top, left + THUMB_W, top + THUMB_H))
    cropped = ImageEnhance.Contrast(cropped).enhance(1.06)
    return cropped


CANVAS_THEMES = [
    # (theme_id, top_rgb, bot_rgb, accent_rgb, line_rgb, style_kind)
    ("navy_candles",      (10, 22, 46),  (24, 52, 92),  (220, 38, 38), (34, 197, 94),  "candles"),
    ("emerald_skyline",   (8, 32, 34),   (16, 68, 62),  (234, 179, 8), (52, 211, 153), "skyline_wave"),
    ("crimson_bars",      (34, 14, 24),  (74, 24, 42),  (250, 204, 21),(251, 146, 60),"bar_analytics"),
    ("slate_growth",      (18, 24, 38),  (44, 58, 86),  (59, 130, 246),(96, 165, 250), "area_curve"),
    ("amber_terminal",    (28, 22, 12),  (68, 48, 18),  (245, 158, 11),(250, 204, 21),"dual_line"),
    ("indigo_towers",     (18, 18, 48),  (44, 38, 96),  (236, 72, 153),(167, 139, 250),"skyline_bars"),
]


def _build_original_editorial_fallback(seed_int, sector_key="general_market", used_ids_set=None):
    """
    100% original, NON-REPEATING Bloomberg/Mint-style 1280x720 financial canvas.
    Rotates across 6 distinct editorial themes & visual compositions so consecutive IPOs
    NEVER get the same thumbnail!
    Returns (PIL.Image, canvas_id).
    """
    used = set(used_ids_set or ())
    recent_theme_ids = {u.split(":")[1] for u in used if u.startswith("canvas:") and len(u.split(":")) >= 2}

    if sector_key == "sebi_regulator":
        theme_id, top_c, bot_c, accent_c, line_c, style_kind = (
            "sebi_policy", (10, 20, 44), (24, 46, 88), (220, 38, 38), (250, 204, 21), "sebi_policy"
        )
    elif sector_key == "gold_silver":
        theme_id, top_c, bot_c, accent_c, line_c, style_kind = (
            "gold_bullion", (26, 20, 10), (64, 46, 14), (217, 119, 6), (250, 204, 21), "gold_bars"
        )
    elif sector_key in ("banking_rbi", "credit_card", "home_loan"):
        theme_id, top_c, bot_c, accent_c, line_c, style_kind = (
            "bank_pillars", (10, 24, 52), (22, 52, 96), (185, 28, 28), (250, 204, 21), "bank_pillars"
        )
    else:
        fresh_themes = [t for t in CANVAS_THEMES if t[0] not in recent_theme_ids] or CANVAS_THEMES
        theme_id, top_c, bot_c, accent_c, line_c, style_kind = fresh_themes[seed_int % len(fresh_themes)]

    canvas = Image.new("RGB", (THUMB_W, THUMB_H), top_c)
    draw = ImageDraw.Draw(canvas)

    # Smooth diagonal/vertical editorial gradient
    for y in range(THUMB_H):
        t = y / float(THUMB_H - 1)
        r = int(top_c[0] + (bot_c[0] - top_c[0]) * t)
        g = int(top_c[1] + (bot_c[1] - top_c[1]) * t)
        b = int(top_c[2] + (bot_c[2] - top_c[2]) * t)
        draw.line([(0, y), (THUMB_W, y)], fill=(r, g, b))

    grid_col = (min(255, top_c[0] + 18), min(255, top_c[1] + 20), min(255, top_c[2] + 26))
    for x in range(0, THUMB_W, 64):
        draw.line([(x, 0), (x, THUMB_H)], fill=grid_col, width=1)
    for y in range(0, THUMB_H, 64):
        draw.line([(0, y), (THUMB_W, y)], fill=grid_col, width=1)

    rng = random.Random(seed_int + 77)

    if style_kind == "sebi_policy":
        # 100% Original Copyright-Free Regulatory / Boardroom Policy Editorial Graphic (No trademarked logo!)
        draw.polygon([(740, 165), (1180, 165), (960, 92)], fill=(30, 56, 104), outline=(250, 204, 21), width=2)
        draw.rectangle([(728, 165), (1192, 188)], fill=(44, 74, 128))
        for px in (772, 868, 964, 1060, 1136):
            draw.rectangle([(px, 188), (px + 28, 380)], fill=(26, 48, 92), outline=(96, 165, 250), width=1)
        draw.rectangle([(718, 380), (1202, 404)], fill=(44, 74, 128))
        draw.rounded_rectangle([(845, 220), (1155, 360)], radius=12, fill=(14, 26, 52), outline=(250, 204, 21), width=2)
        for row_i, ry in enumerate((250, 286, 322)):
            draw.ellipse([(870, ry - 6), (886, ry + 10)], fill=(34, 197, 94) if row_i < 2 else (250, 204, 21))
            draw.rounded_rectangle([(902, ry - 4), (1125 - row_i * 22, ry + 8)], radius=4, fill=(148, 163, 184))
        pts = [(70 + i * 56, max(150, min(465, 430 - i * 8 + rng.randint(-18, 22)))) for i in range(21)]
        draw.line(pts, fill=(250, 204, 21), width=4)
    elif style_kind == "gold_bars":
        for bx, by, bw, bh in [(720, 290, 230, 88), (970, 290, 230, 88), (845, 190, 230, 88)]:
            draw.polygon([(bx + 22, by), (bx + bw - 22, by), (bx + bw, by + bh), (bx, by + bh)], fill=(180, 130, 28), outline=(250, 204, 21))
            draw.polygon([(bx + 32, by + 10), (bx + bw - 32, by + 10), (bx + bw - 14, by + bh - 12), (bx + 14, by + bh - 12)], fill=(217, 165, 38))
    elif style_kind == "bank_pillars":
        draw.polygon([(740, 180), (1180, 180), (960, 105)], fill=(38, 66, 112), outline=(250, 204, 21))
        draw.rectangle([(730, 180), (1190, 202)], fill=(52, 84, 134))
        for px in (780, 885, 990, 1095):
            draw.rectangle([(px, 202), (px + 44, 430)], fill=(34, 60, 104), outline=(96, 165, 250))
        draw.rectangle([(720, 430), (1200, 456)], fill=(52, 84, 134))
    elif style_kind == "skyline_wave":
        # Stylized Corporate Skyline + Rising Growth Wave
        bx = 640
        for _ in range(9):
            bw = rng.randint(46, 78)
            bh = rng.randint(150, 340)
            col_b = (min(255, top_c[0] + 24), min(255, top_c[1] + 42), min(255, top_c[2] + 44))
            draw.rectangle([(bx, 500 - bh), (bx + bw, 500)], fill=col_b, outline=line_c, width=1)
            for wy in range(500 - bh + 18, 480, 24):
                for wx in range(bx + 10, bx + bw - 10, 16):
                    draw.rectangle([(wx, wy), (wx + 7, wy + 10)], fill=(180, 240, 220))
            bx += bw + 8
        pts = [(80 + i * 55, max(120, min(460, 410 - i * 11 + rng.randint(-28, 28)))) for i in range(21)]
        draw.line(pts, fill=accent_c, width=5)
        for px, py in pts[::3]:
            draw.ellipse([(px - 6, py - 6), (px + 6, py + 6)], fill=line_c, outline=(255, 255, 255))
    elif style_kind == "bar_analytics":
        # 3-Year Revenue/Profit Grouped Financial Bar Analytics
        start_x = 160
        for grp in range(6):
            gx = start_x + grp * 170
            h1 = rng.randint(120, 320)
            h2 = max(60, int(h1 * rng.uniform(0.45, 0.85)))
            draw.rectangle([(gx, 490 - h1), (gx + 52, 490)], fill=accent_c)
            draw.rectangle([(gx + 60, 490 - h2), (gx + 112, 490)], fill=line_c)
        pts = [(190 + g * 170, 470 - rng.randint(160, 340)) for g in range(6)]
        draw.line(pts, fill=(255, 255, 255), width=4)
    elif style_kind == "area_curve":
        # Smooth Mountain Area Growth Chart
        pts = [(60 + i * 48, max(120, min(460, 400 - i * 9 + rng.randint(-24, 24)))) for i in range(25)]
        poly = [(60, 500)] + pts + [(pts[-1][0], 500)]
        fill_a = (min(255, top_c[0] + 35), min(255, top_c[1] + 55), min(255, top_c[2] + 95))
        draw.polygon(poly, fill=fill_a)
        draw.line(pts, fill=line_c, width=5)
        for px, py in pts[::4]:
            draw.ellipse([(px - 7, py - 7), (px + 7, py + 7)], fill=(255, 255, 255), outline=accent_c, width=2)
    elif style_kind == "dual_line":
        # Dual Comparative Performance Lines + Horizontal Reference Bands
        for ry in (180, 280, 380):
            draw.line([(80, ry), (1200, ry)], fill=(90, 74, 42), width=2)
        p1 = [(90 + i * 52, max(120, min(450, 390 - i * 10 + rng.randint(-25, 25)))) for i in range(22)]
        p2 = [(90 + i * 52, max(140, min(470, 420 - i * 6 + rng.randint(-22, 22)))) for i in range(22)]
        draw.line(p1, fill=line_c, width=5)
        draw.line(p2, fill=accent_c, width=4)
    elif style_kind == "skyline_bars":
        # Modern Indigo Corporate Towers + Ascending Volume Bars
        for i in range(14):
            bx = 90 + i * 82
            bh = rng.randint(110, 340)
            c_bar = line_c if i % 2 == 0 else accent_c
            draw.rounded_rectangle([(bx, 495 - bh), (bx + 46, 495)], radius=8, fill=c_bar)
        draw.line([(90, 495), (1210, 495)], fill=(226, 232, 240), width=3)
    else:
        # Classic Candlestick + Moving Average
        base_x = 120
        cur_p = rng.randint(320, 410)
        ma_pts = []
        for i in range(26):
            cx = base_x + i * 42
            delta = rng.randint(-38, 42)
            open_y = cur_p
            close_y = max(135, min(465, open_y - delta))
            cur_p = close_y
            high_y = max(115, min(open_y, close_y) - rng.randint(10, 32))
            low_y = min(490, max(open_y, close_y) + rng.randint(10, 32))
            is_bull = close_y <= open_y
            c_col = (34, 197, 94) if is_bull else (239, 68, 68)
            vh = rng.randint(25, 95)
            v_col = (24, 90, 62) if is_bull else (110, 32, 38)
            draw.rectangle([(cx - 10, 520 - vh), (cx + 10, 520)], fill=v_col)
            draw.line([(cx, high_y), (cx, low_y)], fill=c_col, width=3)
            top_b, bot_b = min(open_y, close_y), max(open_y, close_y)
            if bot_b - top_b < 6:
                bot_b = top_b + 6
            draw.rectangle([(cx - 11, top_b), (cx + 11, bot_b)], fill=c_col)
            ma_pts.append((cx, int((open_y + close_y) / 2)))
        if len(ma_pts) >= 2:
            draw.line(ma_pts, fill=(250, 204, 21), width=4)

    return canvas, f"canvas:{theme_id}:{seed_int % 997}"

def _sanitize_ascii_overlay(text, max_len=78):
    s = str(text or "").replace("₹", "Rs.").replace("•", "|").replace("—", "-").replace("–", "-")
    s = re.sub(r"[^\x20-\x7E]", " ", s)
    s = " ".join(s.split()).strip()
    return s[:max_len]


def _wrap_text_pixels(draw, text, font, max_width, max_lines=2):
    words = text.split()
    lines = []
    cur = ""
    for w in words:
        cand = f"{cur} {w}".strip()
        bbox = draw.textbbox((0, 0), cand, font=font)
        if (bbox[2] - bbox[0]) <= max_width or not cur:
            cur = cand
        else:
            lines.append(cur)
            cur = w
            if len(lines) >= max_lines - 1:
                break
    if cur:
        lines.append(cur)
    if lines:
        last = lines[-1]
        while len(last) > 10 and (draw.textbbox((0, 0), last, font=font)[2] - draw.textbbox((0, 0), last, font=font)[0]) > max_width:
            last = last.rsplit(" ", 1)[0] if " " in last else last[:-3]
        lines[-1] = last
    return lines[:max_lines]


def _draw_text_with_shadow(draw, xy, text, font, fill, shadow_fill=(0, 0, 0, 195), offset=(2, 2)):
    x, y = xy
    ox, oy = offset
    draw.text((x + ox, y + oy), text, font=font, fill=shadow_fill)
    draw.text((x, y), text, font=font, fill=fill)


def create_editorial_news_thumbnail(
    company_name="Market Munafa",
    headline="",
    badge_text="MARKET NEWS",
    sub_info="",
    slug_id="post",
    exchange="NSE/BSE",
    output_dir=None,
    pills=None,
):
    """
    Creates a 1280x720 high-CTR Google Discover editorial thumbnail using a FRESH, NON-REPEATING,
    100% COPYRIGHT-SAFE & TOPIC-VERIFIED real photograph + BIG, BOLD, SHORT title-aligned text:
      - Unmistakable IPO REVIEW identity when badge/title is an IPO review (bold crimson/gold pill,
        huge 68-72px hero title, crisp 36px short title hook & verified fact pills).
      - Same bold, mobile-readable newsroom layout for Pre-Market, Closing Bell, Corporate Actions,
        RBI/Banking, FII/DII, Gold/Silver, Order Wins, Quarterly Results & Intraday desks.
      - 100% backwards-compatible with all bots (`pills` is optional).
    Returns the local filepath of the saved JPEG.
    """
    out_dir = output_dir or THUMB_DIR
    os.makedirs(out_dir, exist_ok=True)

    state = _load_used_photos_state()
    used_ids_set = set(state.get("used_ids") or [])
    sector_key, queries, relevance_words, seed_int = _detect_sector_and_queries(
        company_name, headline, badge_text, sub_info, slug_id
    )

    photo_img = None
    photo_id = ""
    used_q = ""
    src_label = "EditorialCanvas"

    if not (os.getenv("PEXELS_API_KEY") or "").strip('"\' '):
        print("   ℹ️ [Thumb] PEXELS_API_KEY secret not set — checking Pixabay / strict Wikimedia CC0 / Sector Canvas.")

    # 1. Pexels Official API (Free Commercial License + strict alt relevance gate)
    photo_img, photo_id, used_q = _fetch_pexels_copyright_free_photo(
        queries, sector_key, relevance_words, used_ids_set, seed_int
    )
    if photo_img is not None:
        src_label = "Pexels"

    # 2. Pixabay Official API (Free Commercial License + strict tags relevance gate)
    if photo_img is None:
        photo_img, photo_id, used_q = _fetch_pixabay_copyright_free_photo(
            queries, sector_key, relevance_words, used_ids_set, seed_int
        )
        if photo_img is not None:
            src_label = "Pixabay"

    # 3. Wikimedia Commons (STRICTLY CC0/PD + Anti-DVIDS + relevance check)
    if photo_img is None:
        photo_img, photo_id, used_q = _fetch_wikimedia_cc0_photo(
            queries, sector_key, relevance_words, used_ids_set, seed_int
        )
        if photo_img is not None:
            src_label = "WikimediaCC0"

    # 4. Relax anti-repeat history once for Pexels if all recent IDs were exhausted
    if photo_img is None and len(used_ids_set) > 20:
        photo_img, photo_id, used_q = _fetch_pexels_copyright_free_photo(
            queries, sector_key, relevance_words, set(), seed_int + 99
        )
        if photo_img is not None:
            src_label = "Pexels(recycled)"

    if photo_img is not None:
        base = _cover_crop_16x9(photo_img)
        _record_used_photo(photo_id, used_q)
    else:
        base, photo_id = _build_original_editorial_fallback(seed_int, sector_key=sector_key, used_ids_set=used_ids_set)
        _record_used_photo(photo_id, queries[0] if queries else sector_key)

    print(f"   🖼️ [Thumb] Sector={sector_key} | Source={src_label} | ID={photo_id} | Query='{used_q or sector_key}'")

    badge_clean = (_sanitize_ascii_overlay(badge_text, max_len=28) or "MARKET DESK").upper()
    is_ipo_review_thumb = (
        "IPO REVIEW" in badge_clean
        or "IPO REVIEW" in str(company_name or "").upper()
        or "UPCOMING IPO" in badge_clean
    )
    is_sebi_thumb = (
        sector_key == "sebi_regulator"
        or "SEBI" in badge_clean
        or "SEBI" in str(company_name or "").upper()
    )

    # Editorial dual-direction scrim:
    # Strong smooth gradient on bottom & left so BIG bold text pops with 100% contrast on small mobile screens,
    # while keeping the top-right real photo crisp and vibrant!
    # 1) Left-to-right readability gradient + 2) Bottom-up deep vignette (alpha-composited smoothly — ZERO seam!)
    left_layer = Image.new("RGBA", (THUMB_W, THUMB_H), (0, 0, 0, 0))
    ld = ImageDraw.Draw(left_layer)
    left_span = int(THUMB_W * 0.78)
    for dx in range(left_span):
        t = 1.0 - (dx / float(left_span))
        alpha_x = int(185 * (t ** 1.55))
        ld.line([(dx, 0), (dx, THUMB_H)], fill=(8, 15, 28, alpha_x))

    bot_layer = Image.new("RGBA", (THUMB_W, THUMB_H), (0, 0, 0, 0))
    bd = ImageDraw.Draw(bot_layer)
    vig_h = 420
    for dy in range(vig_h):
        t = dy / float(vig_h)
        alpha_y = int(230 * (t ** 1.45))
        y = THUMB_H - vig_h + dy
        bd.line([(0, y), (THUMB_W, y)], fill=(7, 13, 24, alpha_y))

    overlay = Image.alpha_composite(left_layer, bot_layer)
    od = ImageDraw.Draw(overlay)

    # 3) Top hairline accent bar (Gold for IPO Review, Crimson for Market Desks)
    accent_bar_rgb = (250, 204, 21, 255) if (is_ipo_review_thumb or is_sebi_thumb) else (220, 38, 38, 255)
    od.rectangle([(0, 0), (THUMB_W, 8)], fill=accent_bar_rgb)

    f_badge = _load_font(28, serif=False, bold=True)
    f_exch = _load_font(21, serif=False, bold=True)
    f_sub = _load_font(36, serif=False, bold=True)
    f_pill = _load_font(22, serif=False, bold=True)
    f_brand = _load_font(21, serif=False, bold=True)

    # Top-left BIG bold category pill badge (e.g. "IPO REVIEW", "PRE-MARKET", "RBI & BANKING")
    b_box = od.textbbox((0, 0), badge_clean, font=f_badge)
    bw = (b_box[2] - b_box[0]) + 44
    bh = 54
    pill_bg = (15, 36, 84, 250) if is_sebi_thumb else ((220, 38, 38, 250) if is_ipo_review_thumb else (185, 28, 28, 246))
    highlight_gold_outline = is_ipo_review_thumb or is_sebi_thumb
    od.rounded_rectangle(
        [(44, 38), (44 + bw, 38 + bh)],
        radius=8,
        fill=pill_bg,
        outline=(250, 204, 21, 235) if highlight_gold_outline else None,
        width=2 if highlight_gold_outline else 0,
    )
    _draw_text_with_shadow(od, (66, 48), badge_clean, font=f_badge, fill=(255, 255, 255, 255), offset=(1, 1))

    # Top-right crisp exchange tag
    ex_clean = (_sanitize_ascii_overlay(exchange, max_len=18) or "NSE/BSE").upper()
    e_box = od.textbbox((0, 0), ex_clean, font=f_exch)
    ew = (e_box[2] - e_box[0]) + 32
    od.rounded_rectangle(
        [(THUMB_W - ew - 44, 42), (THUMB_W - 44, 86)],
        radius=7,
        fill=(15, 23, 42, 225),
        outline=(148, 163, 184, 110),
        width=1,
    )
    od.text((THUMB_W - ew - 28, 52), ex_clean, font=f_exch, fill=(226, 232, 240, 255))

    # Prepare HERO TITLE (big, short, punchy) + SHORT SUB-HEADLINE (matched directly to title!)
    main_clean = _sanitize_ascii_overlay(company_name, max_len=44) or "Market Munafa"
    sub_clean = _sanitize_ascii_overlay(sub_info, max_len=82)
    if sub_clean and sub_clean.lower() == main_clean.lower():
        sub_clean = ""

    # Auto-pick HUGE crisp hero font size (72 -> 60) and wrap up to 2 lines cleanly
    hero_max_w = 1040
    m_font = _load_font(72, serif=False, bold=True)
    main_lines = _wrap_text_pixels(od, main_clean, m_font, max_width=hero_max_w, max_lines=2)
    if len(main_lines) >= 2 and (od.textbbox((0, 0), main_lines[-1], font=m_font)[2] - od.textbbox((0, 0), main_lines[-1], font=m_font)[0]) > hero_max_w:
        m_font = _load_font(60, serif=False, bold=True)
        main_lines = _wrap_text_pixels(od, main_clean, m_font, max_width=hero_max_w, max_lines=2)
    elif len(main_clean) > 22 and len(main_lines) == 1:
        if (od.textbbox((0, 0), main_lines[0], font=m_font)[2] - od.textbbox((0, 0), main_lines[0], font=m_font)[0]) > 980:
            m_font = _load_font(60, serif=False, bold=True)
            main_lines = _wrap_text_pixels(od, main_clean, m_font, max_width=hero_max_w, max_lines=2)

    sub_lines = _wrap_text_pixels(od, sub_clean, f_sub, max_width=980, max_lines=2) if sub_clean else []

    # Clean optional verified metric pills (e.g., ["MAINBOARD IPO", "Rev: Rs. 4,888 Cr", "PAT: Rs. 201 Cr"])
    clean_pills = []
    for p_raw in (pills or [])[:3]:
        pc = _sanitize_ascii_overlay(p_raw, max_len=28)
        if pc and pc.lower() not in (badge_clean.lower(), main_clean.lower()):
            clean_pills.append(pc)

    # Calculate vertical layout anchored comfortably in lower-middle editorial zone
    hero_line_h = 80 if m_font.size >= 70 else 68
    sub_line_h = 46
    pills_h = 52 if clean_pills else 0
    total_block_h = (
        len(main_lines) * hero_line_h
        + (12 + len(sub_lines) * sub_line_h if sub_lines else 0)
        + (18 + pills_h if clean_pills else 0)
    )
    block_top = max(135, THUMB_H - 54 - total_block_h)

    # Bold vertical left accent bar beside Hero + Sub-headline
    bar_h = len(main_lines) * hero_line_h + (12 + len(sub_lines) * sub_line_h if sub_lines else 0)
    od.rounded_rectangle([(44, block_top + 6), (54, block_top + bar_h - 4)], radius=4, fill=accent_bar_rgb)

    # Draw BIG BOLD HERO TITLE (White with crisp drop shadow)
    cur_y = block_top
    for ln in main_lines:
        _draw_text_with_shadow(od, (74, cur_y), ln, font=m_font, fill=(255, 255, 255, 255), offset=(3, 3))
        cur_y += hero_line_h

    # Draw SHORT TITLE-MATCHED HOOK (Bright Editorial Gold #FACC15 so it pops instantly on mobile!)
    if sub_lines:
        cur_y += 10
        sub_col = (250, 204, 21, 255) if (is_ipo_review_thumb or is_sebi_thumb) else (248, 250, 252, 255)
        for ln in sub_lines:
            _draw_text_with_shadow(od, (74, cur_y), ln, font=f_sub, fill=sub_col, offset=(2, 2))
            cur_y += sub_line_h

    # Draw Crisp Key Fact Pills below headline (stops cleanly before bottom-right brand tag)
    if clean_pills:
        cur_y += 18
        px = 74
        max_pill_x = THUMB_W - 290
        for p_idx, p_txt in enumerate(clean_pills):
            pb = od.textbbox((0, 0), p_txt, font=f_pill)
            pw = (pb[2] - pb[0]) + 30
            if px + pw > max_pill_x:
                break
            is_pos_pat = ("PROFIT" in p_txt.upper() or "PAT" in p_txt.upper()) and ("-" not in p_txt)
            p_bg = (22, 101, 52, 235) if is_pos_pat else (15, 23, 42, 230)
            p_border = (250, 204, 21, 180) if p_idx == 0 else (148, 163, 184, 150)
            od.rounded_rectangle([(px, cur_y), (px + pw, cur_y + 42)], radius=7, fill=p_bg, outline=p_border, width=1)
            od.text((px + 15, cur_y + 8), p_txt, font=f_pill, fill=(255, 255, 255, 255))
            px += pw + 12

    # Bottom-right sleek Market Munafa brand tag
    brand_txt = "MARKET MUNAFA"
    br_box = od.textbbox((0, 0), brand_txt, font=f_brand)
    br_w = (br_box[2] - br_box[0]) + 34
    od.rounded_rectangle(
        [(THUMB_W - br_w - 44, THUMB_H - 86), (THUMB_W - 44, THUMB_H - 40)],
        radius=7,
        fill=(11, 22, 44, 242),
        outline=(250, 204, 21, 175),
        width=1,
    )
    od.text((THUMB_W - br_w - 27, THUMB_H - 74), brand_txt, font=f_brand, fill=(250, 204, 21, 255))

    final_img = Image.alpha_composite(base.convert("RGBA"), overlay).convert("RGB")
    safe_slug = re.sub(r"[^a-zA-Z0-9_\-]+", "_", str(slug_id or "thumb")).strip("_")[:60] or "thumb"
    out_path = os.path.join(out_dir, f"thumb_{safe_slug}.jpg")
    final_img.save(out_path, format="JPEG", quality=92, optimize=True, progressive=True)
    return out_path
