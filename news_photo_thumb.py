"""
news_photo_thumb.py — 100% Copyright-Safe, Screener-Aware, Story-Driven AI + Stock 1280x720 Thumbnail Engine
=============================================================================================================
Upgraded directly from Market Munafa's `news_photo_thumb.py` — 100% drop-in compatible with ALL bots:
  - market_pulse_bot.py (IPO Review, DRHP, GMP, Allotment, RBI/Banking, PIB & Trade Deals, Pre-Market, Closing, Gold/Silver)
  - SACHIN_NEWS.PY (Order Wins)
  - bse_pdf_bot.py (Quarterly Results)
  - daily_market_news_bot.py (SEBI / Large-Cap / Breaking / Daily Market News)
  - Intraday_bot.py (Nifty & Bank Nifty Pivots)

Key Features:
  1. Distinct POSITIVE vs NEGATIVE Movement, Lighting & Emotion for EVERY Topic:
     - POSITIVE: Bright daylight/sunlit scenes, upbeat forward movement (walking, cheering, applauding,
       handshakes), glowing emerald-green upward graphs, emerald-green top badge (▲) & accent strip.
     - NEGATIVE: Moody dusk/tense office lighting, stressed/concerned/skeptical postures (holding head,
       frowning, crossed arms), crimson-red downward graphs, crimson-red top badge (▼) & accent strip.
  2. Clean Frosted Editorial News Card Overlay (Bloomberg / Mint Style):
     - Sleek dark translucent rounded card at bottom-left with a crisp emerald/crimson vertical left bar
     - Sharp bold Company Name on Line 1
     - Structured pipe-separated (`|`) Company Details on Line 2 (CMP, Order Value, Client, MCap,
       Revenue, Net Profit, Price Band, Lot Size, GMP, etc.) with automatic green/red metric coloring
     - Compact top-left category pill badge + crisp `marketmunafa.com` bottom-right watermark.
  3. Screener.in Company Business Lookup (cached 7 days in `.screener_thumb_cache.json`):
     - Automatically detects the company's real business (pharma campus, chemical plant, railway viaduct,
       solar park, defence hangar, bank HQ, steel/engineering factory, IT campus, auto assembly) so
       every company post gets a matching real-world location!
  4. Unique Non-Repeating Story Scenes per Topic + Anti-Repeat History (`.used_thumb_photos.json`):
     - Separate dedicated multi-variant scenes for Positive News, Negative News, Positive Results
       (waiting with phones vs happy Market Munafa early readers + TV graph), Weak Results, Order Wins,
       Positive IPO Review (applauding investors), Risky IPO Review (skeptical frowning investors + faint
       fundamentals), IPO GMP, IPO Allotment (home laptop celebration), IPO DRHP, RBI Bank Notice
       (2 managers — scolding official vs stressed manager holding head), Bank Queue, Credit Card,
       PMO & Trade Deals, Gold/Silver, Breaking News, FII/DII, and Market Wrap.
  5. 100% Copyright-Safe Fallback Chain:
     Cloudflare Workers AI (`flux-1-schnell` / SDXL) -> Pexels API -> Pixabay API -> Wikimedia CC0 -> Editorial Canvas.

Required GitHub Actions Secrets for Cloudflare Workers AI:
  - CF_ACCOUNT_ID   (Cloudflare Account ID)
  - CF_API_TOKEN    (Cloudflare API Token with Workers AI Read/Run permission)
"""

import base64
import hashlib
import html as html_lib
import io
import json
import math
import os
import random
import re
import urllib.parse
from datetime import datetime, timedelta, timezone

import requests
from PIL import Image, ImageDraw, ImageEnhance, ImageFilter, ImageFont, ImageOps

IST_TZ = timezone(timedelta(hours=5, minutes=30))
THUMB_DIR = os.getenv("THUMBNAIL_DIR", "thumbnails").strip() or "thumbnails"
USED_PHOTOS_STATE_FILE = os.getenv("USED_THUMB_PHOTOS_FILE", ".used_thumb_photos.json").strip() or ".used_thumb_photos.json"
SCREENER_CACHE_FILE = os.getenv("SCREENER_THUMB_CACHE_FILE", ".screener_thumb_cache.json").strip() or ".screener_thumb_cache.json"
MAX_REMEMBERED_PHOTOS = 250
THUMB_W, THUMB_H = 1280, 720
THUMB_OUTPUT_FORMAT = (os.getenv("THUMB_OUTPUT_FORMAT", "jpeg") or "jpeg").strip().lower()
THUMB_MAX_KB = max(35, min(220, int(os.getenv("THUMB_MAX_KB", "85"))))
SITE_BRAND = os.getenv("THUMB_BRAND_TEXT", "marketmunafa.com").strip() or "marketmunafa.com"

# Cloudflare Workers AI Configuration
CF_ACCOUNT_ID = (
    os.getenv("CF_ACCOUNT_ID")
    or os.getenv("CLOUDFLARE_ACCOUNT_ID")
    or ""
).strip("\"' ")
CF_API_TOKEN = (
    os.getenv("CF_API_TOKEN")
    or os.getenv("CLOUDFLARE_API_TOKEN")
    or os.getenv("CF_AI_TOKEN")
    or ""
).strip("\"' ")
CF_AI_IMAGE_MODEL = (
    os.getenv("CF_AI_IMAGE_MODEL")
    or "@cf/black-forest-labs/flux-1-schnell"
).strip("\"' ")
CF_AI_FALLBACK_MODEL = (
    os.getenv("CF_AI_FALLBACK_MODEL")
    or "@cf/stabilityai/stable-diffusion-xl-base-1.0"
).strip("\"' ")
CF_AI_STEPS = max(4, min(8, int(os.getenv("CF_AI_STEPS", "6"))))
CF_AI_THUMB_WORKER_URL = (os.getenv("CF_AI_THUMB_WORKER_URL") or "").strip("\"' ")
ENABLE_CF_AI_THUMBS = os.getenv("ENABLE_CF_AI_THUMBS", "true").strip().lower() not in ("0", "false", "no")
ENABLE_SCREENER_CONTEXT = os.getenv("ENABLE_SCREENER_THUMB_CONTEXT", "true").strip().lower() not in ("0", "false", "no")

HTTP_HEADERS = {
    "User-Agent": "MarketMunafaEditorialBot/3.2 (https://marketmunafa.com; editorial-thumbnails)",
    "Accept": "application/json, image/*;q=0.9, */*;q=0.8",
}

SCREENER_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36",
    "Accept": "application/json, text/html;q=0.9, */*;q=0.8",
    "Accept-Language": "en-IN,en;q=0.9",
}

# ==========================================
# 0. SECTOR CONFIGS & REAL-WORLD LOCATIONS
# ==========================================
SECTOR_CONFIGS = [
    (
        "credit_card",
        r"\b(credit\s*card|debit\s*card|lounge|cashback|rupay|visa|mastercard|card\s+rules?|card\s+fee)\b",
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
        r"\b(rbi|reserve\s+bank|repo\s+rate|mpc|sbi|hdfc|icici|pnb|bank\s+of\s+baroda|union\s+bank|idfc|axis\s+bank|kotak|gramin\s+bank|bank\s+merger|npa|banking|nbfc|microfinance|small\s+finance\s+bank)\b",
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
        r"\b(gold|silver|bullion|comex|mcx|jewel|precious\s+metal|sona|chandi|diamond)\b",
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
        r"\b(crude|brent|wti|oil|petroleum|ongc|bpcl|hpcl|ioc|refinery|gas|cryogenic|lng|petrochemical)\b",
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
        r"\b(solar|wind|renewable|power|grid|transmission|substation|transformer|ntpc|tata\s+power|adani\s+green|waaree|kpi\s+green|energy|inverter)\b",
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
        r"\b(rail|railway|railtel|metro|rvnl|irfc|irctc|train|locomotive|track|signalling|wagon|titagarh|texmaco|jupiter\s+wagons)\b",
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
        r"\b(defence|defense|hal|bel|bdl|mazagon|shipyard|navy|aircraft|aerospace|missile|radar|drone|army|military|munitions)\b",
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
        r"\b(highway|bridge|infra|construction|epc|road|expressway|tunnel|port|airport|water|irrigation|building|cement|steel|realty|real\s+estate)\b",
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
        r"\b(pharma|hospital|healthcare|medical|drug|clinical|biotech|diagnostic|lab|usfda|medicine|api\s+manufactur|formulation|cipla|sun\s+pharma|dr\s+reddy|lupin)\b",
        [
            "pharmaceutical laboratory microscope research",
            "modern hospital building glass facade",
            "medicine vials pharmaceutical production",
            "biotech laboratory scientist research",
        ],
        {"pharma", "pharmaceutical", "lab", "laboratory", "microscope", "medicine", "medical", "hospital", "clinic", "healthcare", "biotech", "capsule", "tablet", "vial", "research", "science"},
    ),
    (
        "chemical_plant",
        r"\b(chemical|chemicals|agrochem|pesticide|fertilizer|specialty\s+chem|dye|pigment|fluorochem|polymer|resin|acutaas|crop\s+protection|supreet)\b",
        [
            "chemical industrial manufacturing plant pipes",
            "modern chemical laboratory industrial facility",
            "industrial processing plant stainless steel tanks",
            "factory chemical pipelines twilight industrial",
        ],
        {"chemical", "industrial", "plant", "factory", "pipes", "tank", "laboratory", "manufacturing", "facility", "processing"},
    ),
    (
        "it_tech",
        r"\b(software|it\s+services|tcs|infosys|wipro|hcl|tech\s+mahindra|semiconductor|cloud|data\s+center|cyber|telecom|5g|saas|fintech|insurtech|acko|esds)\b",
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
        r"\b(auto|automobile|ev|electric\s+vehicle|car|truck|tractor|tyre|battery|motors|maruti|tata\s+motors|mahindra|bajaj|forging|chassis|trailer)\b",
        [
            "electric vehicle charging station modern car",
            "automotive factory car assembly line",
            "modern automobile highway driving",
            "commercial truck highway logistics",
        ],
        {"car", "automobile", "automotive", "vehicle", "electric", "charging", "truck", "factory", "assembly", "wheel", "tyre", "tire", "engine", "motor", "highway", "battery"},
    ),
    (
        "manufacturing_industrial",
        r"\b(manufactur|factory|forging|precision|machinery|packaging|containers?|textile|plastics?|pipes?|wires?|cables?|metallurg|engineering|garment|agro|food\s+processing|bearings?|valves?|pumps?|tubes?|lalbaba)\b",
        [
            "modern industrial factory automation robotics manufacturing",
            "precision metal engineering workshop machinery",
            "warehouse logistics supply chain industrial facility",
            "packaging production line modern factory",
            "industrial steel engineering manufacturing plant",
        ],
        {"factory", "industrial", "manufacturing", "machinery", "machine", "engineering", "plant", "warehouse", "steel", "metal", "production", "assembly", "industry", "logistics", "facility", "robotics"},
    ),
    (
        "fmcg_retail",
        r"\b(fmcg|retail|consumer|foods?|beverages?|brewery|apparel|fashion|hotel|hospitality|restaurant|dairy|ecommerce|supermarket|baby\s+products|carlsberg)\b",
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
        r"\b(ipo|allotment|subscription|listing|drhp|udrhp|rhp|registrar|mainboard|sme\s+ipo)\b",
        [
            "stock market chart laptop screen finance",
            "financial district skyscrapers business skyline",
            "stock trading graph analytics monitor",
            "investor smartphone stock market chart",
            "business financial report calculator desk",
            "stock exchange building architecture finance",
        ],
        {"stock", "stocks", "market", "exchange", "trading", "chart", "charts", "graph", "candlestick", "finance", "financial", "business", "skyscraper", "skyscrapers", "skyline", "tower", "office", "laptop", "screen", "monitor", "smartphone", "calculator", "investment", "investor", "economy", "corporate", "money", "bse", "nse", "mumbai", "boardroom", "desk", "building", "city", "tablet"},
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
        ],
        {"stock", "stocks", "trading", "trader", "candlestick", "chart", "graph", "market", "exchange", "ticker", "finance", "financial", "monitor", "screen", "laptop", "tablet", "skyscraper", "skyline", "business", "office", "newspaper", "mumbai", "nse", "bse"},
    ),
]

SECTOR_REAL_ENVIRONMENTS = {
    "solar_power": [
        "a vast sunlit Indian solar power park and automated solar-module manufacturing factory with rows of gleaming blue solar panels and steel structures",
        "a high-tech Indian clean-energy power substation and solar-inverter assembly plant with engineers in safety helmets",
    ],
    "rail_metro": [
        "a modern Indian elevated metro-rail viaduct and high-speed railway signalling depot with a sleek express train moving in the background",
        "a heavy Indian railway wagon and track engineering workshop with steel tracks and rail engineers in reflective safety vests",
    ],
    "defence": [
        "a modern Indian aerospace and defence engineering hangar featuring radar arrays and precision aviation assemblies",
        "an Indian naval shipbuilding dry dock and high-tech defence electronics plant with engineers inspecting blueprints",
    ],
    "infra_epc": [
        "a massive Indian expressway cable-stayed bridge and highway construction site with tower cranes at golden hour",
        "a bustling Indian deep-water container shipping port and heavy civil-engineering logistics terminal",
    ],
    "pharma_health": [
        "a bright modern Indian pharmaceutical research campus in Hyderabad with glass research buildings and palm-lined walkways",
        "a gleaming Indian pharmaceutical cleanroom production line and biotech lab with scientists in white coats",
    ],
    "chemical_plant": [
        "a modern Indian specialty chemical manufacturing plant with stainless-steel reactor towers, distillation columns, and industrial pipelines",
        "an Indian agrochemical and specialty chemical research & plant control facility overlooking reactor towers through glass windows",
    ],
    "it_tech": [
        "a sleek modern Indian IT software tech campus in Bengaluru with glass towers and a high-tech cloud operations center",
        "a contemporary Indian fintech and telecom network operations campus with glowing server racks and software engineers",
    ],
    "auto_ev": [
        "a modern Indian automobile and electric vehicle manufacturing assembly line with robotic arms and sleek vehicles",
        "a bright Indian EV hub and automotive R&D engineering plant with engineers inspecting vehicle assemblies",
    ],
    "manufacturing_industrial": [
        "a modern automated Indian heavy engineering and seamless-tubes/forging factory floor with CNC machinery and engineers in safety helmets",
        "a large Indian precision metal, pipes, and industrial cables manufacturing plant with active dispatch operations",
    ],
    "crude_oil": [
        "an expansive Indian petroleum refinery and cryogenic energy processing facility with gleaming storage spheres",
        "a modern Indian oil & gas industrial terminal with steel pipelines and plant engineers in safety helmets",
    ],
    "fmcg_retail": [
        "a bright modern Indian consumer-goods automated packaging factory and upscale retail flagship plaza",
        "a bustling modern Indian retail mall atrium and high-speed consumer distribution center",
    ],
    "gold_silver": [
        "a luxurious modern Indian bullion vault and Mumbai Zaveri Bazaar showroom with gleaming 24K gold bars and silver ingots",
        "an upscale Indian jewellery and precious metals showroom with warm spotlight reflections",
    ],
    "banking_rbi": [
        "a grand modern Indian corporate bank headquarters in Mumbai BKC with glass architecture and busy banking plaza",
        "a sunlit modern Indian retail bank branch interior with customer service counters and digital boards",
    ],
    "credit_card": [
        "an upscale modern Indian airport lounge and retail checkout counter with metallic credit cards tapping a contactless POS terminal",
        "a sunlit modern Indian cafe desk with premium credit cards, smartphone banking app, and contactless checkout",
    ],
    "home_loan": [
        "a bright modern Indian residential township skyline and bank home-loan advisory cabin with architectural house model and keys",
        "a sleek Indian bank mortgage consultation desk with a young Indian family reviewing home loan approval papers",
    ],
    "general_market": [
        "a bright modern Mumbai BKC corporate financial glass skyscraper plaza with Indian business executives walking outside",
        "a contemporary Indian corporate headquarters glass atrium overlooking Mumbai's sunlit financial skyline",
    ],
}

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

SAFE_WIKIMEDIA_LICENSE_RE = re.compile(
    r"^(cc0|cc-zero|public\s*domain|pd[\s\-_].*|no\s+known\s+copyright\s+restrictions)$",
    flags=re.IGNORECASE,
)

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

NEGATIVE_PATTERNS = [
    r"\b(loss|net\s+loss|swing\s+to\s+loss|loss\s+widened|in\s+red|negative|weak\s+results?)\b",
    r"\b(fall|falls|fell|falling|drop|drops|dropped|crash|crashes|crashed|plunge|plunges|plunged)\b",
    r"\b(slump|slumps|slumped|tumble|tumbles|tank|tanks|tanked|sink|sinks|slide|slides|dip|dips)\b",
    r"\b(bearish|weak|pressure|sell[\s-]*off|selloff|fii\s+selling|outflow|outflows|downgrade|cut)\b",
    r"\b(penalty|fine|fined|gst\s+demand|show[\s-]*cause|tax\s+demand|sebi\s+ban|barred|ban|raid|fraud|default|devaluation|fee\s+hike|rbi\s+notice|rbi\s+action|rbi\s+curb|restricts?|warning|directive)\b",
    r"\b(high\s+risk|high\s+valuation\s+risk|caution|avoid|expensive|overvalued|red\s+flag|litigation|insolvency|nclt|tariff\s+hike|sanction)\b",
    r"\b(decline|declines|declined|down\s+\d|lower|hit\s+low|52[\s-]*week\s+low|underperform|discount)\b",
    r"(?:pat|profit|rev|revenue|nifty|sensex|bank\s+nifty|gold|silver|gmp)\s*[:\-]?\s*-\s*\d",
    r"(?<!\w)-\d+(?:\.\d+)?%",
]

POSITIVE_PATTERNS = [
    r"\b(order\s+wins?|bags?|bagged|wins?|won|secures?|secured|work\s+order|contract|loa|epc)\b",
    r"\b(rally|rallies|surge|surges|surged|jump|jumps|jumped|soar|soars|gain|gains|gained|up\s+\d)\b",
    r"\b(bullish|strong|strong\s+fundamentals?|record\s+high|all[\s-]*time\s+high|breakout|outperform|upgrade|positive)\b",
    r"\b(profit\s+jump|profit\s+up|turnaround|dividend|bonus|buyback|stock\s+split|approval|usfda\s+approval|nod|cleared|trade\s+deal|fta\s+signed|repo\s+cut)\b",
    r"\b(fii\s+buying|dii\s+buying|inflow|inflows|oversubscribed|listing\s+gain|bumper|premium|confirmed)\b",
    r"(?:pat|profit|rev|revenue|nifty|sensex|bank\s+nifty|gold|silver|gmp)\s*[:\-]?\s*\+\s*\d",
    r"\+\d+(?:\.\d+)?%",
]


# ==========================================
# 1. PERSISTENT ANTI-REPEAT & SCREENER CACHE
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
                    "used_scenes": list(data.get("used_scenes") or [])[-40:],
                }
        except Exception:
            pass
    return {"used_ids": [], "used_queries": [], "used_scenes": []}


def _save_used_photos_state(state):
    try:
        out = {
            "used_ids": list(dict.fromkeys(state.get("used_ids") or []))[-MAX_REMEMBERED_PHOTOS:],
            "used_queries": list(state.get("used_queries") or [])[-40:],
            "used_scenes": list(state.get("used_scenes") or [])[-40:],
            "updated_at": datetime.now(IST_TZ).isoformat(timespec="seconds"),
        }
        with open(USED_PHOTOS_STATE_FILE, "w", encoding="utf-8") as f:
            json.dump(out, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def _record_used_photo(photo_id, query_used="", scene_key=""):
    st = _load_used_photos_state()
    if photo_id and photo_id not in st["used_ids"]:
        st["used_ids"].append(photo_id)
    if query_used:
        st["used_queries"].append(query_used)
    if scene_key:
        st["used_scenes"].append(scene_key)
    _save_used_photos_state(st)


def _load_screener_cache():
    if os.path.exists(SCREENER_CACHE_FILE):
        try:
            with open(SCREENER_CACHE_FILE, "r", encoding="utf-8") as f:
                d = json.load(f)
            if isinstance(d, dict):
                return d
        except Exception:
            pass
    return {}


def _save_screener_cache(cache_dict):
    try:
        if len(cache_dict) > 400:
            keys = list(cache_dict.keys())[-400:]
            cache_dict = {k: cache_dict[k] for k in keys}
        with open(SCREENER_CACHE_FILE, "w", encoding="utf-8") as f:
            json.dump(cache_dict, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def _clean_company_for_screener(company_name):
    raw = " ".join(str(company_name or "").split()).strip()
    low = raw.lower()
    skip_terms = (
        "today's results", "daily results", "market munafa", "pre-market", "closing bell",
        "nifty", "sensex", "bank nifty", "gold & silver", "rbi ", "sebi ", "pib ",
        "trade deal", "fii", "dii", "breaking news", "order wins", "india-uk", "india-us",
    )
    if not raw or any(st in low for st in skip_terms):
        return ""
    cleaned = re.sub(r"\s*&\s*Order\s+Wins?.*$", "", raw, flags=re.I)
    cleaned = re.sub(r"\b(IPO|DRHP|UDRHP|GMP|Allotment|Review|Q[1-4]\s*FY\d{2}|Results?)\b", "", cleaned, flags=re.I)
    cleaned = re.sub(r"\([^)]*\)", "", cleaned)
    cleaned = re.sub(r"\b(Limited|Ltd\.?|Private|Pvt\.?)\b", "", cleaned, flags=re.I)
    cleaned = " ".join(cleaned.split()).strip(" -:|,&")
    return cleaned if len(cleaned) >= 3 else ""


def _infer_sector_from_text(text):
    for s_key, pat, _, _ in SECTOR_CONFIGS:
        if s_key in ("ipo_listing", "results_earnings", "intraday_pivots"):
            continue
        if re.search(pat, str(text or ""), flags=re.IGNORECASE):
            return s_key
    return ""


def _fetch_screener_company_context(company_name):
    """
    Lightweight Screener.in lookup (cached 7 days on disk, 5s timeout, 100% failure-safe):
    Learns the company's real business sector AND key ratios (CMP, MCap, P/E) so thumbnails
    show both the real factory/campus AND crisp company details!
    """
    if not ENABLE_SCREENER_CONTEXT:
        return {}
    query_name = _clean_company_for_screener(company_name)
    if not query_name:
        return {}

    cache_key = query_name.lower()
    cache = _load_screener_cache()
    now_ts = datetime.now(IST_TZ).timestamp()
    cached = cache.get(cache_key)
    if isinstance(cached, dict) and (now_ts - float(cached.get("ts") or 0)) < 7 * 86400:
        return cached

    result = {
        "name": query_name,
        "about": "",
        "sector_key": "",
        "industry_phrase": "",
        "mcap_cr": "",
        "cmp": "",
        "pe": "",
        "ts": now_ts,
    }
    try:
        search_url = f"https://www.screener.in/api/company/search/?q={urllib.parse.quote(query_name)}"
        r = requests.get(search_url, headers=SCREENER_HEADERS, timeout=5)
        if r.status_code == 200:
            items = r.json() or []
            if isinstance(items, list) and items:
                top = items[0]
                comp_url = str(top.get("url") or "").strip()
                result["name"] = str(top.get("name") or query_name).strip()
                if comp_url.startswith("/company/"):
                    page_r = requests.get(f"https://www.screener.in{comp_url}", headers=SCREENER_HEADERS, timeout=6)
                    if page_r.status_code == 200 and page_r.text:
                        html_txt = page_r.text
                        about_m = re.search(
                            r'class="[^"]*about[^"]*"[^>]*>(.*?)</div>',
                            html_txt,
                            flags=re.IGNORECASE | re.DOTALL,
                        )
                        about_clean = ""
                        if about_m:
                            about_clean = " ".join(
                                html_lib.unescape(re.sub(r"<[^>]+>", " ", about_m.group(1))).split()
                            )[:280]
                        peer_m = re.findall(r'href="/market/[^"]+"[^>]*>([^<]+)</a>', html_txt, flags=re.I)
                        sector_tags = " ".join(html_lib.unescape(x).strip() for x in peer_m[:4])
                        combined_info = f"{result['name']} {sector_tags} {about_clean}".strip()
                        result["about"] = about_clean
                        result["sector_key"] = _infer_sector_from_text(combined_info)
                        if sector_tags:
                            result["industry_phrase"] = " ".join(sector_tags.split())[:80]

                        # Extract quick top ratios (Market Cap, Current Price, Stock P/E) if visible
                        mcap_m = re.search(r"Market Cap.*?<span[^>]*class=\"number\"[^>]*>([0-9,\.]+)</span>", html_txt, flags=re.I | re.S)
                        cmp_m = re.search(r"Current Price.*?<span[^>]*class=\"number\"[^>]*>([0-9,\.]+)</span>", html_txt, flags=re.I | re.S)
                        pe_m = re.search(r"Stock P/E.*?<span[^>]*class=\"number\"[^>]*>([0-9,\.]+)</span>", html_txt, flags=re.I | re.S)
                        if mcap_m:
                            result["mcap_cr"] = mcap_m.group(1).strip()
                        if cmp_m:
                            result["cmp"] = cmp_m.group(1).strip()
                        if pe_m:
                            result["pe"] = pe_m.group(1).strip()
    except Exception:
        pass

    cache[cache_key] = result
    _save_screener_cache(cache)
    return result


# ==========================================
# 2. SMART SENTIMENT, TOPIC & SECTOR DETECTION
# ==========================================
def detect_thumbnail_sentiment(
    company_name="",
    headline="",
    badge_text="",
    sub_info="",
    pills=None,
    sentiment=None,
):
    if sentiment:
        s_low = str(sentiment).strip().lower()
        if any(k in s_low for k in ("neg", "bear", "red", "down", "loss", "caution", "risk", "notice", "penalty", "weak")):
            return "negative"
        if any(k in s_low for k in ("pos", "bull", "green", "up", "gain", "strong")):
            return "positive"

    blob = " ".join([
        str(company_name or ""),
        str(headline or ""),
        str(badge_text or ""),
        str(sub_info or ""),
        " ".join(str(x) for x in (pills or [])),
    ]).lower()

    neg_score = sum(1 for pat in NEGATIVE_PATTERNS if re.search(pat, blob, flags=re.I))
    pos_score = sum(1 for pat in POSITIVE_PATTERNS if re.search(pat, blob, flags=re.I))

    if re.search(
        r"\b(gst\s+show[\s-]*cause|show[\s-]*cause|penalty|fine|fined|rbi\s+notice|rbi\s+action|sebi\s+ban|"
        r"net\s+loss|swing\s+to\s+loss|weak\s+results?|high\s+risk|high\s+valuation\s+risk|crashes?|plunges?|slumps?|tanks?|sell[\s-]*off|devaluation)\b",
        blob,
        flags=re.I,
    ):
        neg_score += 2

    if neg_score > pos_score and neg_score >= 1:
        return "negative"
    return "positive"


def detect_story_topic(
    badge_text="",
    headline="",
    company_name="",
    sub_info="",
    pills=None,
    topic=None,
):
    valid_topics = {
        "rbi_bank_notice", "rbi_policy", "credit_card", "banking_queue",
        "pib_trade", "ipo_drhp", "ipo_review", "ipo_gmp", "ipo_allotment",
        "orders", "results", "breaking_news", "gold_silver",
        "corporate_actions", "fii_dii", "market_wrap", "share_news",
    }
    if topic and str(topic).strip().lower() in valid_topics:
        return str(topic).strip().lower()

    blob = " ".join([
        str(badge_text or ""),
        str(company_name or ""),
        str(headline or ""),
        str(sub_info or ""),
        " ".join(str(x) for x in (pills or [])),
    ]).lower()

    if re.search(r"\b(rbi|reserve\s+bank)\b", blob) and re.search(
        r"\b(penalty|fine|fined|notice|show[\s-]*cause|ban|barred|curb|restrict|action|warning|cancel|licence|license|directive)\b",
        blob,
    ):
        return "rbi_bank_notice"

    if re.search(r"\b(breaking\s+news|breaking|flash\s+alert|sebi\s+breaking|sebi\s+key\s+decision|sebi\s+ban|urgent\s+alert)\b", blob):
        return "breaking_news"

    if re.search(r"\b(drhp|udrhp|draft\s+red\s+herring|files?\s+drhp|sebi\s+drhp)\b", blob):
        return "ipo_drhp"
    if re.search(r"\b(allotment|basis\s+of\s+allotment|allotment\s+chances?|allotment\s+status|listing\s+day)\b", blob):
        return "ipo_allotment"
    if re.search(r"\b(gmp|grey\s+market|subscription\s+day|live\s+subscription|oversubscribed)\b", blob) and "ipo" in blob:
        return "ipo_gmp"
    if re.search(r"\b(ipo|rhp|initial\s+public\s+offer|mainboard\s+ipo|sme\s+ipo)\b", blob):
        return "ipo_review"

    if re.search(r"\b(pib|pmo|prime\s+minister|trade\s+deal|fta|free\s+trade|bilateral\s+trade|cabinet\s+approv|commerce\s+ministry|export\s+policy|tariff|customs\s+duty|govt\s+policy)\b", blob):
        return "pib_trade"

    if re.search(r"\b(credit\s*card|debit\s*card|lounge|cashback|rupay|visa|mastercard|card\s+rules?|card\s+fee)\b", blob):
        return "credit_card"

    if re.search(r"\b(rbi|reserve\s+bank|repo\s+rate|mpc|monetary\s+policy|crr|slr|rbi\s+governor|rbi\s+circular)\b", blob):
        return "rbi_policy"

    if re.search(r"\b(bank|banking|fd\s+rate|home\s+loan|mclr|upi|npci|hdfc\s+bank|icici\s+bank|sbi|pnb|bank\s+of\s+baroda|union\s+bank|axis\s+bank|kotak|idfc|gramin\s+bank|account\s+rule)\b", blob):
        return "banking_queue"

    if re.search(r"\b(order\s+wins?|work\s+order|purchase\s+order|epc\s+contract|bags?\s+.*order|wins?\s+.*order|contract\s+worth|loa\b)\b", blob):
        return "orders"

    if re.search(r"\b(quarterly\s+results?|daily\s+results?|stocks?\s+result|weak\s+results?|q[1-4]\s*fy\d{2}|earnings|pat\s+[+-]?\d|net\s+profit|net\s+loss)\b", blob):
        return "results"

    if re.search(r"\b(gold|silver|bullion|mcx|comex|crude\s+oil|brent|commodity)\b", blob):
        return "gold_silver"

    if re.search(r"\b(dividend|bonus\s+share|stock\s+split|buyback|buy[\s-]*back|ex[\s-]*date|record\s+date|corporate\s+action)\b", blob):
        return "corporate_actions"

    if re.search(r"\b(fii|dii|bulk\s+deal|block\s+deal|institutional\s+flow|insider\s+trading)\b", blob):
        return "fii_dii"

    if re.search(r"\b(pre[\s-]*market|closing\s+bell|closing\s+wrap|gift\s+nifty|nifty\s+50|sensex|bank\s+nifty|intraday|pivot\s+level)\b", blob):
        return "market_wrap"

    return "share_news"


def _detect_sector_and_queries(company_name, headline, badge_text, sub_info, slug_id, screener_ctx=None):
    blob = f"{company_name} {headline} {badge_text} {sub_info}".strip()
    state = _load_used_photos_state()
    recent_qs = set(state.get("used_queries") or [])

    sector_key = (screener_ctx or {}).get("sector_key") or ""
    base_pool = None
    relevance_words = None

    if sector_key:
        for s_key, _, q_list, rel_words in SECTOR_CONFIGS:
            if s_key == sector_key:
                base_pool = list(q_list)
                relevance_words = set(rel_words)
                break

    if not base_pool:
        sector_key = DEFAULT_SECTOR_KEY
        base_pool = list(DEFAULT_MARKET_QUERIES)
        relevance_words = set(DEFAULT_RELEVANCE_WORDS)
        for s_key, pat, q_list, rel_words in SECTOR_CONFIGS:
            if re.search(pat, blob, flags=re.IGNORECASE):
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


def _pick_non_repeating_variant(topic, sentiment, variants, seed_int, used_scenes_set):
    indexed = [(f"{topic}:{sentiment}:v{i}", v) for i, v in enumerate(variants)]
    fresh = [item for item in indexed if item[0] not in used_scenes_set]
    pool = fresh or indexed
    return pool[seed_int % len(pool)]


def _extract_screen_label(company_name, topic):
    raw = " ".join(str(company_name or "").split()).strip()
    ascii_only = re.sub(r"[^A-Za-z0-9 &.\-+]", " ", raw)
    ascii_only = re.sub(r"\b(Limited|Ltd|Private|Pvt|Corporation|Corp|Today'?s)\b", "", ascii_only, flags=re.I)
    ascii_only = re.sub(r"\(\d{1,2}\s+[A-Za-z]+\s+\d{4}\)", "", ascii_only)
    ascii_only = re.sub(r"\s*&\s*Order\s+Wins?", "", ascii_only, flags=re.I)
    ascii_only = " ".join(ascii_only.split()).strip(" -&|:")

    generic = {"daily results", "quarterly results", "order wins", "market news", "market munafa"}
    if ascii_only and ascii_only.lower() not in generic:
        if len(ascii_only) <= 22:
            return ascii_only
        words, out = ascii_only.split(), ""
        for w in words:
            cand = f"{out} {w}".strip()
            if len(cand) <= 22:
                out = cand
            else:
                break
        if len(out) >= 3:
            return out

    defaults = {
        "rbi_bank_notice": "RBI NOTICE",
        "rbi_policy": "RBI POLICY",
        "credit_card": "CREDIT CARD",
        "banking_queue": "BANKING UPDATE",
        "pib_trade": "INDIA TRADE DEAL",
        "ipo_drhp": "SEBI DRHP",
        "ipo_review": "IPO REVIEW",
        "ipo_gmp": "IPO GMP LIVE",
        "ipo_allotment": "IPO ALLOTMENT",
        "orders": "ORDER WIN",
        "results": "Q2 RESULTS",
        "breaking_news": "BREAKING NEWS",
        "gold_silver": "GOLD & SILVER",
        "corporate_actions": "DIVIDEND & BONUS",
        "fii_dii": "FII / DII FLOW",
        "market_wrap": "NIFTY & SENSEX",
    }
    return defaults.get(topic, "MARKET UPDATE")


# ==========================================
# 3. DUAL-MOVEMENT STORY-DRIVEN CLOUDFLARE WORKERS AI PROMPT ENGINE
# ==========================================
def build_story_ai_prompt(
    topic,
    sentiment,
    sector_key,
    company_name="",
    screener_ctx=None,
    seed_int=0,
    used_scenes_set=None,
):
    """
    Generates distinct POSITIVE vs NEGATIVE scenes, lighting, body movement & locations
    for EVERY Market Munafa topic (ZERO text inside AI image except clean screen graphics —
    Pillow draws the crisp, spelling-perfect editorial card at the bottom!).
    Returns (prompt_text, scene_key).
    """
    is_neg = (sentiment == "negative")
    used_scenes = set(used_scenes_set or ())
    screen_lbl = _extract_screen_label(company_name, topic)
    safe_lbl = screen_lbl.replace('"', "").replace("'", "").strip()[:22]

    env_pool = SECTOR_REAL_ENVIRONMENTS.get(sector_key, SECTOR_REAL_ENVIRONMENTS["general_market"])
    company_env = env_pool[seed_int % len(env_pool)]
    about_hint = ""
    if screener_ctx and screener_ctx.get("industry_phrase"):
        ind_clean = re.sub(r"[^A-Za-z0-9 &,\-]", "", str(screener_ctx["industry_phrase"]))[:48]
        if ind_clean:
            about_hint = f" ({ind_clean} sector)"

    green_graph = "a vivid glowing emerald-green upward candlestick & bar chart with a sharp rising green arrow"
    red_graph = "a dramatic glowing crimson-red downward candlestick & bar chart with a sharp falling red arrow"

    # ---- SEPARATE POSITIVE & NEGATIVE STORY SCENES PER TOPIC ----
    if topic == "rbi_bank_notice":
        variants = [
            (
                "Candid dramatic wide-angle editorial photograph inside a large modern Indian bank executive office: "
                "on the left, a stern senior RBI regulatory officer in a dark tailored suit leans forward across a mahogany desk speaking loudly "
                "and pointing firmly at a red-stamped RBI Notice folder; on the right, a stressed Indian bank branch manager in shirt and tie sits "
                "slumped in his leather chair holding his head in both hands in deep shock and worry. "
                f"On the office glass wall screen behind them glows {red_graph}."
            ),
            (
                "Tense candid photograph inside a Mumbai bank headquarters compliance boardroom at dusk: "
                "an angry senior banking director stands gesturing forcefully over an official red RBI penalty notice on the table, "
                "while the opposite branch manager sits holding his forehead in both hands in visible distress; "
                f"through glass partitions anxious staff look on, and a wall monitor displays {red_graph}."
            ),
        ]

    elif topic == "rbi_policy":
        if is_neg:
            variants = [
                (
                    "Moody overcast wide-angle news photograph outside the classical Mumbai Reserve Bank of India (RBI) headquarters "
                    "with serious Indian economists and business reporters reading strict policy circulars beneath a digital plaza ticker showing "
                    f"{red_graph}."
                ),
                (
                    "Tense editorial photograph inside a Mumbai central-banking policy press hall with warm marble columns: "
                    f"bond traders and journalists looking concerned as a large wall display shows {red_graph}."
                ),
            ]
        else:
            variants = [
                (
                    "Bright sunlit wide-angle news photograph outside the grand Mumbai Reserve Bank of India (RBI) headquarters "
                    "with smiling Indian economists and financial reporters walking forward discussing positive policy news beside a glass ticker showing "
                    f"{green_graph}."
                ),
                (
                    "Upbeat editorial photograph inside a prestigious Mumbai monetary-policy briefing hall with marble columns: "
                    f"officials and economists gesturing optimistically as a large wall screen behind them glows with {green_graph}."
                ),
            ]

    elif topic == "credit_card":
        if is_neg:
            variants = [
                (
                    "Sharp candid lifestyle news photograph at a modern Indian airport lounge reception desk: "
                    "an Indian traveler holding a metallic credit card near a contactless POS terminal looks visibly surprised and annoyed "
                    "at a glowing red card fee-hike warning screen on his smartphone under subtle crimson accent light."
                ),
                (
                    "Candid editorial photograph at a sunlit Indian cafe table: a young Indian professional holding a metallic credit card "
                    "frowns in displeasure while reviewing revised credit-card charges on a laptop with subtle red warning visuals."
                ),
            ]
        else:
            variants = [
                (
                    "Bright upbeat lifestyle photograph at an upscale modern Indian airport lounge and retail checkout counter: "
                    "a smiling Indian customer happily taps a sleek metallic credit card on a contactless POS terminal with green approval glow "
                    "and cashback reward smile."
                ),
                (
                    "Sunlit editorial photograph at a modern Indian cafe desk: a cheerful Indian professional holding a metallic credit card "
                    "and smartphone celebrating instant reward points with bright natural daylight."
                ),
            ]

    elif topic == "banking_queue":
        if is_neg:
            variants = [
                (
                    "Candid photojournalism shot inside a crowded Indian bank branch: "
                    "a long queue of everyday Indian men and women customers holding passbooks and phones look impatient and concerned "
                    f"while glancing up at a wall-mounted digital bank notice TV displaying {red_graph}."
                ),
                (
                    "Overcast dusk editorial photograph outside a large Indian bank branch building with customers gathered anxiously "
                    f"checking smartphones beneath a bank facade ticker showing {red_graph}."
                ),
            ]
        else:
            variants = [
                (
                    "Bright sunlit candid photojournalism shot inside a neat modern Indian bank branch: "
                    "Indian customers standing smoothly in an organized line along brass stanchions holding passbooks and phones, "
                    f"smiling calmly as a bright wall-mounted banking display TV shows {green_graph}."
                ),
                (
                    "Bright sunny architectural photograph of a grand modern Indian bank headquarters glass tower in Mumbai BKC "
                    "with confident Indian customers and executives walking forward outside, subtle glass reflection showing "
                    f"{green_graph}."
                ),
                (
                    "Warm sunlit photograph inside a modern Indian bank advisory cabin: "
                    "a friendly bank manager explaining positive FD/home-loan approval papers across a desk to a smiling Indian family, "
                    f"with a sleek wall display showing {green_graph}."
                ),
            ]

    elif topic == "pib_trade":
        if is_neg:
            variants = [
                (
                    "Dramatic overcast news photograph outside the iconic New Delhi PMO / South Block red-sandstone government building "
                    "with serious policy journalists gathered outside and a modern briefing display showing global tariff pressure and "
                    f"{red_graph}."
                ),
            ]
        else:
            variants = [
                (
                    "Grand sunlit diplomatic news photograph inside a majestic New Delhi sandstone-and-glass summit hall overlooking the iconic "
                    "New Delhi PMO South Block building with Indian tricolor flags fluttering outside: "
                    "two senior Indian and foreign national trade leaders in crisp bandhgala and formal suit shake hands warmly while exchanging signed leather Trade Deal folders, "
                    f"with a giant summit wall behind them glowing with golden world trade-route arcs and {green_graph}."
                ),
                (
                    "Majestic golden-hour wide-angle news photograph of the iconic New Delhi PMO / South Block sandstone building exterior "
                    "with Indian tricolor flags waving proudly under clear sunlight, economic journalists walking outside, and a sleek glass briefing display showing "
                    f"golden global trade arcs and {green_graph}."
                ),
            ]

    elif topic == "ipo_review":
        if is_neg:
            variants = [
                (
                    "Cinematic candid editorial photograph inside a modern Indian IPO roadshow auditorium: "
                    "on the right stage, a smiling company MD and CEO in sharp suits gesture optimistically toward a bright screen showing rosy projections; "
                    "in the left foreground, everyday Indian retail IPO applicants sit with crossed arms, frowning skeptically and showing clear dissatisfaction while holding prospectus booklets. "
                    "Subtle faint translucent financial metrics (Revenue, Debt, high P/E grid) shimmer softly on the glass background wall."
                ),
                (
                    "Moody candid newsroom photograph of an Indian corporate IPO investor meet: "
                    "executives passionately pitch bullish slides on stage while foreground retail investors shake their heads in doubt "
                    f"scrutinizing offer documents, with faint ghosted company fundamentals on the glass partition and {red_graph}."
                ),
            ]
        else:
            variants = [
                (
                    "Bright sunlit wide-angle editorial photograph inside a modern Indian IPO investor roadshow auditorium in Mumbai: "
                    "on the right stage, a smiling Indian company MD and leadership team in tailored suits confidently present audited growth charts "
                    f"and {green_graph} on a large screen; in the left foreground, everyday Indian retail IPO investors and analysts smile warmly, "
                    "nod in approval and applaud enthusiastically while holding prospectus booklets. "
                    "Subtle faint translucent strong financial fundamentals shimmer cleanly on the glass background wall."
                ),
                (
                    "Bright upbeat editorial photograph inside a sunlit Mumbai BKC IPO briefing lounge overlooking "
                    f"{company_env}{about_hint}: Indian equity analysts and retail investors smile and discuss strong IPO fundamentals over tablets "
                    f"beside a bright glass display glowing with {green_graph}."
                ),
            ]

    elif topic == "ipo_drhp":
        variants = [
            (
                f"Sunlit editorial photograph inside a modern Mumbai BKC corporate boardroom with wide glass windows overlooking {company_env}{about_hint}: "
                "official SEBI DRHP filing binders and fountain pens sit on a polished table as Indian investment bankers review papers positively "
                f"beside a sleek wall monitor showing {red_graph if is_neg else green_graph}."
            ),
            (
                f"Crisp daytime architectural photograph outside {company_env}{about_hint} with company executives carrying SEBI DRHP filing folders "
                f"walking briskly past a modern glass lobby reflecting {red_graph if is_neg else green_graph}."
            ),
        ]

    elif topic == "ipo_gmp":
        if is_neg:
            variants = [
                (
                    "Overcast candid photograph outside a modern Mumbai BKC financial glass plaza: "
                    "Indian retail investors and traders gather checking smartphones with worried frowns beneath a giant architectural LED screen "
                    f"on the glass tower showing falling subscription demand and {red_graph}."
                ),
            ]
        else:
            variants = [
                (
                    "Energetic sunlit street-level editorial photograph outside a bustling modern Mumbai BKC financial glass plaza in bright daylight: "
                    "excited young Indian retail investors and HNI traders walk and gather smiling while checking surging IPO GMP on their smartphones, "
                    f"with a giant sunlit architectural LED ticker on the glass tower behind them glowing with {green_graph}."
                ),
                (
                    "Vibrant candid photograph inside a sunlit modern Indian brokerage cafe lounge: "
                    "young investors high-five over laptops and phones tracking booming IPO subscription demand beneath a wall display showing "
                    f"{green_graph}."
                ),
            ]

    elif topic == "ipo_allotment":
        if is_neg:
            variants = [
                (
                    "Authentic candid lifestyle photograph in a quiet Indian home study room: "
                    "a young Indian investor sits at a wooden desk looking disappointed while checking IPO allotment status on a laptop and smartphone, "
                    f"with a soft TV screen in the background displaying {red_graph}."
                ),
            ]
        else:
            variants = [
                (
                    "Warm sunlit candid lifestyle photograph in a bright modern Indian home study room: "
                    "an excited young Indian couple sit at a wooden desk cheering happily and pumping their fists while looking at a bright green "
                    "IPO allotment confirmation screen on their laptop and smartphone, with a wall TV in the background showing an Indian stock exchange listing bell ceremony."
                ),
                (
                    "Celebratory wide-angle photograph inside a grand Mumbai NSE/BSE listing ceremony hall with ringing bell podium, "
                    f"applauding investors, and a large curved listing wall glowing with {green_graph}."
                ),
            ]

    elif topic == "results":
        if is_neg:
            variants = [
                (
                    "Moody dusk candid editorial photograph inside a Mumbai equity research cabin during a disappointing quarterly earnings release: "
                    "stressed Indian financial analysts in formal shirts lean back holding their foreheads and shaking their heads in concern "
                    "while reviewing quarterly loss statements on dual monitors, with a large wall TV behind them displaying "
                    f"{red_graph}."
                ),
                (
                    "Tense dimly lit newsroom photograph inside a corporate brokerage lounge: "
                    "disappointed Indian investors look worried at red earnings numbers on smartphones while a large wall-mounted TV prominently shows "
                    f"{red_graph}."
                ),
            ]
        else:
            variants = [
                (
                    "Lively bright candid storytelling photograph inside a sunlit modern Indian brokerage investor lounge: "
                    "on the left side, anxious Indian retail investors sit clutching their smartphones looking impatient while refreshing screens waiting for quarterly results; "
                    "on the right foreground, a cheerful group of smart Indian investors holding a tablet who ALREADY saw the results early are celebrating happily, "
                    "high-fiving and laughing playfully toward the waiting crowd. "
                    f"Mounted prominently on the back wall is a huge widescreen TV displaying {green_graph}."
                ),
                (
                    "Upbeat candid photograph inside a bright modern Indian corporate office lounge during earnings hour: "
                    "several people wait nervously on their phones while a joyful group nearby holding tablets celebrate early quarterly profit news, "
                    f"with a big wall TV clearly showing {green_graph}."
                ),
            ]

    elif topic == "orders":
        variants = [
            (
                f"Dynamic golden-hour wide-angle industrial photograph right on location at {company_env}{about_hint}: "
                "Indian project engineers in crisp white safety helmets and reflective vests shake hands proudly with smiling senior corporate executives in blazers "
                "holding rolled blueprints, energetic forward execution movement across the live site."
            ),
            (
                f"Bright sunlit modern Indian corporate contract-signing hall with panoramic floor-to-ceiling glass revealing {company_env}{about_hint} outside: "
                "smiling senior corporate executives and client officials shake hands firmly over signed contract folders and blueprints, "
                f"while a sleek glass display beside them glows with {green_graph}."
            ),
            (
                f"Crisp daytime industrial photojournalism at {company_env}{about_hint} operating at peak energy: "
                "engineers and plant supervisors walk briskly inspecting massive new machinery and dispatch operations beside a glowing site status monitor showing "
                f"{green_graph}."
            ),
        ]

    elif topic == "gold_silver":
        variants = [
            (
                "Rich wide-angle editorial photograph inside a gleaming Mumbai Zaveri Bazaar bullion vault and showroom: "
                "stacked 24K gold bars, shiny silver ingots, and coins sparkle in the foreground under dramatic spotlights, "
                + (
                    f"with concerned bullion dealers checking a wall monitor glowing with {red_graph}."
                    if is_neg else
                    f"with smiling bullion dealers and investors watching a wall monitor glowing with {green_graph}."
                )
            ),
        ]

    elif topic == "breaking_news":
        variants = [
            (
                "High-energy live Indian financial TV broadcast newsroom and control center with studio cameras, bustling journalists rushing with news scripts, "
                f"and a massive curved broadcast wall dominating the background with {red_graph if is_neg else green_graph}."
            ),
            (
                "Dramatic wide-angle exterior shot of Mumbai Dalal Street financial district with glowing skyscraper LED boards, "
                + (
                    f"tense brokers and reporters rushing outside at dusk beneath a huge street wall glowing with {red_graph}."
                    if is_neg else
                    f"energetic brokers and reporters walking briskly in bright daylight beneath a huge street wall glowing with {green_graph}."
                )
            ),
        ]

    elif topic == "corporate_actions":
        variants = [
            (
                f"Bright sunlit corporate shareholder boardroom overlooking {company_env}{about_hint}: "
                "smiling Indian executives and investors celebrating dividend/bonus announcements with crisp documents and a glass display showing "
                f"{green_graph}."
            ),
        ]

    elif topic in ("fii_dii", "market_wrap"):
        if is_neg:
            variants = [
                (
                    "Moody dusk candid photograph inside a Mumbai institutional equity brokerage desk during a steep market sell-off: "
                    f"stressed Indian traders gripping their desks and staring tensely at multi-monitor red charts while a panoramic wall glows with {red_graph}."
                ),
            ]
        else:
            variants = [
                (
                    "Bright sunlit wide-angle photograph outside Mumbai Dalal Street financial glass skyline: "
                    "confident Indian fund managers and institutional brokers walking briskly and smiling with tablets beneath a huge glowing atrium wall showing "
                    f"{green_graph}."
                ),
            ]

    else:  # share_news — Sharp Positive vs Negative Movement & Lighting!
        if is_neg:
            variants = [
                (
                    f"Dramatic dusk editorial news photograph inside a dimly lit corporate office directly overlooking {company_env}{about_hint} through wide glass windows: "
                    "tense Indian company directors and compliance managers in formal shirts look visibly stressed and worried, one executive holding his forehead while pointing at a red-stamped notice folder on the desk, "
                    f"while a glass-wall monitor displays {red_graph}."
                ),
                (
                    f"Moody overcast wide-angle photograph outside {company_env}{about_hint}: "
                    "concerned corporate managers and plant engineers stand holding urgent inspection folders with grave expressions, "
                    f"subtle crimson glass reflection showing {red_graph}."
                ),
            ]
        else:
            variants = [
                (
                    f"Bright sunlit candid wide-angle news photograph outside {company_env}{about_hint}: "
                    "smiling Indian corporate executives and engineers/specialists in business suits and work attire walk briskly forward together clapping and celebrating a major milestone, "
                    f"dynamic upbeat forward movement, with the sleek glass building facade reflecting {green_graph}."
                ),
                (
                    f"Vibrant sunlit editorial photograph inside a modern corporate office overlooking {company_env}{about_hint} through panoramic windows: "
                    "smiling Indian executives shake hands and celebrate strong company momentum beside a crisp glass display showing "
                    f"{green_graph}."
                ),
            ]

    scene_key, chosen_scene = _pick_non_repeating_variant(topic, sentiment, variants, seed_int, used_scenes)

    full_prompt = (
        f"{chosen_scene} "
        "Keep the bottom-left 28% area clean and slightly shadowed for crisp news headline overlay. "
        "Shot on Sony A7R IV, 24mm f/2.8 DSLR lens, ultra-realistic candid photojournalism, authentic Indian people and attire, "
        "sharp natural focus, 16:9 widescreen composition. "
        "Strictly NO watermarks, NO corner logos, NO bottom caption boxes, NO garbled random text."
    )
    return full_prompt, scene_key


def _decode_cf_image_response(resp):
    ct = (resp.headers.get("Content-Type") or "").lower()
    if ct.startswith("image/"):
        return Image.open(io.BytesIO(resp.content)).convert("RGB")
    try:
        data = resp.json()
    except Exception:
        return None
    if not isinstance(data, dict):
        return None
    b64_img = (
        (data.get("result") or {}).get("image")
        if isinstance(data.get("result"), dict)
        else data.get("image")
    )
    if b64_img and isinstance(b64_img, str):
        if "," in b64_img and b64_img.startswith("data:"):
            b64_img = b64_img.split(",", 1)[1]
        raw = base64.b64decode(b64_img)
        return Image.open(io.BytesIO(raw)).convert("RGB")
    return None


def _generate_cf_workers_ai_photo(prompt, timeout=55):
    if not ENABLE_CF_AI_THUMBS:
        return None, ""

    if CF_AI_THUMB_WORKER_URL:
        try:
            r = requests.post(
                CF_AI_THUMB_WORKER_URL,
                json={"prompt": prompt, "width": THUMB_W, "height": THUMB_H, "steps": CF_AI_STEPS},
                timeout=timeout,
            )
            if r.status_code == 200 and r.content:
                img = _decode_cf_image_response(r)
                if img is not None:
                    return ImageOps.fit(img, (THUMB_W, THUMB_H), method=Image.Resampling.LANCZOS), "cf_worker"
        except Exception as exc:
            print(f"   ⚠️ [Thumb] CF Worker proxy warning: {exc}")

    cf_acc = (os.getenv("CF_ACCOUNT_ID") or os.getenv("CLOUDFLARE_ACCOUNT_ID") or CF_ACCOUNT_ID or "").strip("\"' ")
    cf_tok = (os.getenv("CF_API_TOKEN") or os.getenv("CLOUDFLARE_API_TOKEN") or os.getenv("CF_AI_TOKEN") or CF_API_TOKEN or "").strip("\"' ")
    if not (cf_acc and cf_tok):
        return None, ""

    headers = {
        "Authorization": f"Bearer {cf_tok}",
        "Content-Type": "application/json",
    }
    models = list(dict.fromkeys([m for m in (CF_AI_IMAGE_MODEL, CF_AI_FALLBACK_MODEL) if m]))
    for model_id in models:
        url = f"https://api.cloudflare.com/client/v4/accounts/{cf_acc}/ai/run/{model_id}"
        payload_variants = (
            [{"prompt": prompt, "steps": CF_AI_STEPS, "width": 1024, "height": 576}, {"prompt": prompt, "steps": CF_AI_STEPS}]
            if "flux" in model_id.lower()
            else [{"prompt": prompt, "num_steps": 18, "width": 1024, "height": 576}, {"prompt": prompt}]
        )
        for payload in payload_variants:
            try:
                r = requests.post(url, headers=headers, json=payload, timeout=timeout)
                if r.status_code == 200 and r.content:
                    img = _decode_cf_image_response(r)
                    if img is not None:
                        tag = f"cf_ai:{model_id.split('/')[-1]}:{hashlib.md5(prompt.encode('utf-8')).hexdigest()[:8]}"
                        return ImageOps.fit(img, (THUMB_W, THUMB_H), method=Image.Resampling.LANCZOS), tag
                elif r.status_code == 400:
                    continue
                else:
                    print(f"   ⚠️ [Thumb] Cloudflare AI ({model_id}) HTTP {r.status_code}: {r.text[:140]}")
                    break
            except Exception as exc:
                print(f"   ⚠️ [Thumb] Cloudflare AI ({model_id}) error: {exc}")
                break
    return None, ""


# ==========================================
# 4. 100% COPYRIGHT-SAFE STOCK FALLBACKS (PRESERVED)
# ==========================================
def _is_photo_relevant_to_sector(meta_text, sector_key, relevance_words, min_matches=1):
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


def _download_valid_landscape_image(img_url, timeout=14):
    try:
        r = requests.get(img_url, headers=HTTP_HEADERS, timeout=timeout)
        if r.status_code != 200 or not r.content or len(r.content) < 12000:
            return None
        img = Image.open(io.BytesIO(r.content)).convert("RGB")
        w, h = img.size
        if w < 640 or h < 360 or (w / max(h, 1)) < 1.15:
            return None
        return img
    except Exception:
        return None


def _fetch_pexels_copyright_free_photo(queries, sector_key, relevance_words, used_ids_set, seed_int):
    api_key = (os.getenv("PEXELS_API_KEY") or "").strip("\"' ")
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
                candidates = []
                for p in photos:
                    pid = f"pexels:{p.get('id')}"
                    if pid in used_ids_set:
                        continue
                    w, h = int(p.get("width") or 0), int(p.get("height") or 0)
                    if w < 900 or h < 500 or (w / max(h, 1)) < 1.25:
                        continue
                    meta_blob = f"{p.get('alt') or ''} {str(p.get('url') or '').replace('-', ' ')}"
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
    api_key = (os.getenv("PIXABAY_API_KEY") or "").strip("\"' ")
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
                if not _is_photo_relevant_to_sector(str(h_item.get("tags") or ""), sector_key, relevance_words, min_matches=1):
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
                if any(bw in title.lower() for bw in BAD_WIKIMEDIA_TITLE_WORDS):
                    continue
                ii = (pg.get("imageinfo") or [{}])[0]
                if str(ii.get("mime") or "").lower() not in ("image/jpeg", "image/png", "image/webp"):
                    continue
                w, h = int(ii.get("width") or 0), int(ii.get("height") or 0)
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
# 5. SENTIMENT-AWARE EDITORIAL CANVAS FALLBACK
# ==========================================
def _load_font(size, bold=True):
    if bold:
        candidates = [
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
            "/usr/share/fonts/truetype/noto/NotoSans-Bold.ttf",
            "/usr/share/fonts/opentype/urw-base35/NimbusSans-Bold.otf",
            "/usr/share/fonts/GoogleSans-Regular.ttf",
            "C:/Windows/Fonts/segoeuib.ttf",
            "C:/Windows/Fonts/arialbd.ttf",
        ]
    else:
        candidates = [
            "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
            "/usr/share/fonts/truetype/noto/NotoSans-Regular.ttf",
            "/usr/share/fonts/opentype/urw-base35/NimbusSans-Regular.otf",
            "/usr/share/fonts/GoogleSans-Regular.ttf",
            "C:/Windows/Fonts/segoeui.ttf",
            "C:/Windows/Fonts/arial.ttf",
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
    return ImageEnhance.Contrast(cropped).enhance(1.05)


def _build_original_editorial_fallback(seed_int, sector_key="general_market", sentiment="positive"):
    is_neg = (sentiment == "negative")
    top_c = (40, 11, 16) if is_neg else ((28, 22, 10) if sector_key == "gold_silver" else (8, 36, 28))
    bot_c = (10, 14, 22)

    canvas = Image.new("RGB", (THUMB_W, THUMB_H), top_c)
    draw = ImageDraw.Draw(canvas)
    for y in range(THUMB_H):
        t = y / float(THUMB_H - 1)
        r = int(top_c[0] + (bot_c[0] - top_c[0]) * t)
        g = int(top_c[1] + (bot_c[1] - top_c[1]) * t)
        b = int(top_c[2] + (bot_c[2] - top_c[2]) * t)
        draw.line([(0, y), (THUMB_W, y)], fill=(r, g, b))

    grid_col = (62, 22, 28) if is_neg else (18, 60, 48)
    for x in range(64, THUMB_W, 96):
        draw.line([(x, 0), (x, THUMB_H)], fill=grid_col, width=1)
    for y in range(64, THUMB_H, 84):
        draw.line([(0, y), (THUMB_W, y)], fill=grid_col, width=1)

    bar_col = (128, 26, 36) if is_neg else (16, 106, 72)
    heights = [60, 95, 65, 130, 95, 155, 118, 185, 145, 205, 175, 230]
    if is_neg:
        heights = list(reversed(heights))
    for i, bh in enumerate(heights):
        bx = 490 + i * 62
        draw.rectangle([(bx, THUMB_H - 60 - bh), (bx + 36, THUMB_H - 60)], fill=bar_col)

    glow_layer = Image.new("RGBA", (THUMB_W, THUMB_H), (0, 0, 0, 0))
    gdraw = ImageDraw.Draw(glow_layer)
    accent = (248, 70, 70, 255) if is_neg else (52, 232, 136, 255)
    soft_glow = (239, 68, 68, 130) if is_neg else (34, 197, 94, 130)

    pts = (
        [(430, 145), (535, 205), (615, 180), (715, 285), (795, 260), (900, 380), (975, 350), (1095, 480), (1190, 540)]
        if is_neg else
        [(430, 545), (535, 485), (615, 515), (715, 410), (795, 440), (900, 315), (975, 345), (1095, 195), (1190, 110)]
    )
    gdraw.line(pts, fill=soft_glow, width=18, joint="curve")
    canvas = Image.alpha_composite(canvas.convert("RGBA"), glow_layer.filter(ImageFilter.GaussianBlur(radius=9)))
    fdraw = ImageDraw.Draw(canvas)
    fdraw.line(pts, fill=accent, width=8, joint="curve")
    x1, y1 = pts[-2]
    x2, y2 = pts[-1]
    ang = math.atan2(y2 - y1, x2 - x1)
    head_len = 46
    p_l = (x2 - head_len * math.cos(ang - 0.52), y2 - head_len * math.sin(ang - 0.52))
    p_r = (x2 - head_len * math.cos(ang + 0.52), y2 - head_len * math.sin(ang + 0.52))
    fdraw.polygon([(x2 + 8 * math.cos(ang), y2 + 8 * math.sin(ang)), p_l, p_r], fill=accent)

    return canvas.convert("RGB"), f"canvas:{sector_key}:{sentiment}:{seed_int % 997}"


# ==========================================
# 6. CLEAN FROSTED EDITORIAL NEWS CARD OVERLAY (EXACT DEMO STYLE!)
# ==========================================
TOPIC_BADGE_MAP = {
    "rbi_bank_notice": ("RBI NOTICE", "RBI NOTICE"),
    "rbi_policy": ("RBI POLICY", "RBI ALERT"),
    "credit_card": ("CREDIT CARD", "CARD ALERT"),
    "banking_queue": ("BANKING UPDATE", "BANKING ALERT"),
    "pib_trade": ("PIB & TRADE DEAL", "TRADE ALERT"),
    "ipo_drhp": ("IPO DRHP", "IPO DRHP"),
    "ipo_review": ("IPO REVIEW", "IPO REVIEW"),
    "ipo_gmp": ("IPO GMP LIVE", "IPO GMP ALERT"),
    "ipo_allotment": ("IPO ALLOTMENT", "IPO ALLOTMENT"),
    "orders": ("ORDER WIN", "ORDER UPDATE"),
    "results": ("Q2 RESULTS", "WEAK RESULTS"),
    "breaking_news": ("BREAKING NEWS", "BREAKING ALERT"),
    "gold_silver": ("GOLD & SILVER", "BULLION ALERT"),
    "corporate_actions": ("CORPORATE ACTION", "CORPORATE ACTION"),
    "fii_dii": ("FII / DII DATA", "FII SELL-OFF"),
    "market_wrap": ("MARKET WRAP", "MARKET SELL-OFF"),
    "share_news": ("POSITIVE NEWS", "NEGATIVE ALERT"),
}


def _sanitize_ascii_overlay(text, max_len=92):
    s = str(text or "").replace("₹", "Rs.").replace("•", "|").replace("—", "-").replace("–", "-")
    s = re.sub(r"[^\x20-\x7E]", " ", s)
    s = " ".join(s.split()).strip()
    return s[:max_len]


def _build_structured_detail_segments(sub_info, pills, screener_ctx, company_name):
    """
    Creates clean structured detail segments for the bottom editorial card
    (e.g., ['Order Value: Rs.14.25 Cr', 'Client: ARCI', 'MCap: Rs.7,541 Cr'])
    so company details are always neat, readable, and never cluttered!
    """
    segments = []
    seen_low = {str(company_name or "").strip().lower()}

    def _add_seg(raw):
        clean = _sanitize_ascii_overlay(raw, max_len=44).strip(" |-:")
        if not clean or len(clean) < 3:
            return
        low = clean.lower()
        if low in seen_low or any(low in s.lower() or s.lower() in low for s in segments):
            return
        seen_low.add(low)
        segments.append(clean)

    # 1. Split sub_info by `|` into crisp pieces
    if sub_info:
        for part in str(sub_info).replace("•", "|").split("|"):
            _add_seg(part)

    # 2. Add any concise pills that aren't already in sub_info
    for p in (pills or [])[:3]:
        _add_seg(p)

    # 3. Enrich with Screener.in CMP / MCap if space allows (up to 3 total segments)
    if screener_ctx and len(segments) < 3:
        if screener_ctx.get("cmp") and not any("cmp" in s.lower() or "price" in s.lower() for s in segments):
            _add_seg(f"CMP: Rs.{screener_ctx['cmp']}")
        if len(segments) < 3 and screener_ctx.get("mcap_cr") and not any("mcap" in s.lower() or "size" in s.lower() for s in segments):
            _add_seg(f"MCap: Rs.{screener_ctx['mcap_cr']} Cr")

    return segments[:3]


def _segment_color(seg_text, sentiment):
    """Colors positive numbers emerald-green, negative/risk alerts coral-red, and neutral facts crisp white."""
    low = seg_text.lower()
    is_neg = (sentiment == "negative")
    if re.search(r"(\-\d|loss|risk|caution|penalty|notice|alert|hike|drop|weak|avoid|down)", low):
        return (248, 113, 113, 255)  # Coral Red
    if re.search(r"(\+\d|strong|approval|win|rs\.?\s*\d|gmp|profit|pat|odds|rally|surge|boost)", low):
        return (248, 113, 113, 255) if (is_neg and "rs." in low and "loss" in low) else (74, 222, 128, 255)  # Bright Emerald
    return (226, 232, 240, 255)  # Clean Soft White


def _draw_text_shadow(draw, xy, text, font, fill, alpha=190):
    x, y = xy
    draw.text((x + 1, y + 2), text, font=font, fill=(0, 0, 0, alpha))
    draw.text((x, y), text, font=font, fill=fill)


def _compose_clean_editorial_card_overlay(
    base_img,
    company_name,
    badge_text,
    sub_info,
    exchange,
    pills,
    topic,
    sentiment,
    screener_ctx=None,
):
    """
    Renders the exact approved Bloomberg/Mint-style clean editorial overlay:
      - Top-Left: Sleek compact emerald (▲) or crimson (▼) category pill badge.
      - Bottom-Left: Minimalist dark translucent frosted card with a crisp left emerald/crimson
        accent bar, sharp bold Company Name (Line 1), and structured pipe-separated (`|`)
        Company Details (Line 2) with automatic green/red highlight coloring.
      - Bottom-Right: Clean crisp `marketmunafa.com` watermark.
    """
    is_neg = (sentiment == "negative")
    comp = base_img.convert("RGBA")

    accent_solid = (220, 38, 38, 255) if is_neg else (22, 163, 74, 255)
    badge_fill = (185, 28, 28, 238) if is_neg else (21, 128, 61, 238)
    white = (255, 255, 255, 255)
    muted_sep = (148, 163, 184, 200)

    # Subtle bottom edge darkening only for domain watermark legibility (keeps 80% of scene bright & untouched!)
    vig = Image.new("RGBA", (THUMB_W, THUMB_H), (0, 0, 0, 0))
    vd = ImageDraw.Draw(vig)
    y_start = int(THUMB_H * 0.78)
    span = float(max(1, THUMB_H - y_start))
    for y in range(y_start, THUMB_H):
        t = (y - y_start) / span
        vd.line([(0, y), (THUMB_W, y)], fill=(8, 12, 20, int(155 * (t ** 1.3))))
    comp = Image.alpha_composite(comp, vig)
    draw = ImageDraw.Draw(comp)

    # 1. Compact Top-Left Category Pill Badge with crisp ▲ / ▼ geometric arrow
    pos_b, neg_b = TOPIC_BADGE_MAP.get(topic, ("MARKET UPDATE", "MARKET ALERT"))
    raw_badge = _sanitize_ascii_overlay(badge_text, max_len=24).upper()
    if not raw_badge or raw_badge in ("MARKET NEWS", "MARKET DESK", "MARKET NEWS | NSE/BSE"):
        raw_badge = neg_b if is_neg else pos_b
    elif topic == "results" and is_neg and "WEAK" not in raw_badge:
        raw_badge = "WEAK RESULTS"

    f_badge = _load_font(22, bold=True)
    b_bb = draw.textbbox((0, 0), raw_badge, font=f_badge)
    bw = (b_bb[2] - b_bb[0]) + 54
    bh = 44
    bx, by = 34, 30
    draw.rounded_rectangle(
        [(bx, by), (bx + bw, by + bh)],
        radius=8,
        fill=badge_fill,
        outline=(255, 255, 255, 75),
        width=1,
    )
    tcx, tcy = bx + 20, by + bh // 2
    if is_neg:
        draw.polygon([(tcx - 6, tcy - 4), (tcx + 6, tcy - 4), (tcx, tcy + 6)], fill=white)
    else:
        draw.polygon([(tcx, tcy - 6), (tcx - 6, tcy + 4), (tcx + 6, tcy + 4)], fill=white)
    draw.text((bx + 36, by + 9), raw_badge, font=f_badge, fill=white)

    # 2. Bottom-Left Frosted Dark Translucent Editorial Details Card
    title_clean = _sanitize_ascii_overlay(company_name, max_len=44) or "Market Munafa"
    detail_segs = _build_structured_detail_segments(sub_info, pills, screener_ctx, title_clean)

    # Fit title cleanly on 1 line inside max card content width (860px)
    max_content_w = 855
    t_sz = 46
    f_title = _load_font(t_sz, bold=True)
    while t_sz > 30:
        t_bb = draw.textbbox((0, 0), title_clean, font=f_title)
        if (t_bb[2] - t_bb[0]) <= max_content_w:
            break
        t_sz -= 2
        f_title = _load_font(t_sz, bold=True)
    t_bb = draw.textbbox((0, 0), title_clean, font=f_title)
    title_w = t_bb[2] - t_bb[0]
    title_h = t_bb[3] - t_bb[1]

    # Fit structured pipe-separated details on 1 clean line
    f_det = _load_font(23, bold=False)
    f_det_b = _load_font(23, bold=True)
    sep_str = "   |   "

    def _measure_segs(segs, font_reg, font_bold):
        if not segs:
            return 0
        total = 0
        sep_w = draw.textbbox((0, 0), sep_str, font=font_reg)[2]
        for idx, sg in enumerate(segs):
            if idx > 0:
                total += sep_w
            f_use = font_bold if _segment_color(sg, sentiment) != (226, 232, 240, 255) else font_reg
            bb = draw.textbbox((0, 0), sg, font=f_use)
            total += (bb[2] - bb[0])
        return total

    det_sz = 23
    while detail_segs and _measure_segs(detail_segs, f_det, f_det_b) > max_content_w:
        if det_sz > 18:
            det_sz -= 1
            f_det = _load_font(det_sz, bold=False)
            f_det_b = _load_font(det_sz, bold=True)
        elif len(detail_segs) > 1:
            detail_segs.pop()
        else:
            detail_segs[0] = detail_segs[0][:44].rstrip(" ,.-") + "..."
            break

    det_w = _measure_segs(detail_segs, f_det, f_det_b) if detail_segs else 0
    content_w = max(title_w, det_w, 360)

    card_pad_l = 28
    card_pad_r = 30
    card_pad_t = 18
    card_pad_b = 20
    gap_lines = 12 if detail_segs else 0
    det_h = (det_sz + 6) if detail_segs else 0

    card_w = min(920, content_w + card_pad_l + card_pad_r + 8)
    card_h = card_pad_t + title_h + gap_lines + det_h + card_pad_b
    cx1 = 34
    cy2 = THUMB_H - 30
    cy1 = cy2 - card_h
    cx2 = cx1 + card_w

    # Draw frosted dark card background (slightly blurred crop from photo + dark slate tint!)
    card_crop = comp.crop((cx1, cy1, cx2, cy2)).filter(ImageFilter.GaussianBlur(radius=9))
    frost_tint = Image.new("RGBA", (card_w, card_h), (14, 21, 33, 206))
    frosted = Image.alpha_composite(card_crop, frost_tint)

    # Rounded mask for clean corners
    mask = Image.new("L", (card_w, card_h), 0)
    md = ImageDraw.Draw(mask)
    md.rounded_rectangle([(0, 0), (card_w - 1, card_h - 1)], radius=12, fill=255)
    comp.paste(frosted, (cx1, cy1), mask)

    draw = ImageDraw.Draw(comp)
    # Subtle glass border around card
    draw.rounded_rectangle([(cx1, cy1), (cx2, cy2)], radius=12, outline=(255, 255, 255, 58), width=1)
    # Crisp vertical Emerald/Crimson left accent bar inside card edge
    draw.rounded_rectangle([(cx1, cy1 + 1), (cx1 + 8, cy2 - 1)], radius=4, fill=accent_solid)

    # Draw Line 1: Crisp Bold Company Name
    tx = cx1 + card_pad_l
    ty = cy1 + card_pad_t - t_bb[1]
    _draw_text_shadow(draw, (tx, ty), title_clean, f_title, white, alpha=140)

    # Draw Line 2: Structured Pipe-Separated Company Details
    if detail_segs:
        dy = cy1 + card_pad_t + title_h + gap_lines
        dx = tx
        sep_w = draw.textbbox((0, 0), sep_str, font=f_det)[2]
        for idx, sg in enumerate(detail_segs):
            if idx > 0:
                draw.text((dx, dy), sep_str, font=f_det, fill=muted_sep)
                dx += sep_w
            col = _segment_color(sg, sentiment)
            f_use = f_det_b if col != (226, 232, 240, 255) else f_det
            draw.text((dx, dy), sg, font=f_use, fill=col)
            bb = draw.textbbox((0, 0), sg, font=f_use)
            dx += (bb[2] - bb[0])

    # 3. Clean Bottom-Right `marketmunafa.com` Watermark
    f_brand = _load_font(22, bold=True)
    brand_txt = SITE_BRAND.lower()
    br_bb = draw.textbbox((0, 0), brand_txt, font=f_brand)
    br_w = br_bb[2] - br_bb[0]
    rx = THUMB_W - 34 - br_w
    ry = THUMB_H - 54
    _draw_text_shadow(draw, (rx, ry), brand_txt, f_brand, (248, 250, 252, 245), alpha=220)

    return comp.convert("RGB")


# ==========================================
# 7. MAIN DROP-IN ENTRY POINT (ALL BOTS COMPATIBLE)
# ==========================================
def create_editorial_news_thumbnail(
    company_name="Market Munafa",
    headline="",
    badge_text="MARKET NEWS",
    sub_info="",
    slug_id="post",
    exchange="NSE/BSE",
    output_dir=None,
    pills=None,
    sentiment=None,
    topic=None,
    **kwargs,
):
    """
    Creates a 1280x720 high-CTR editorial thumbnail:
      1) Checks Screener.in (cached) to learn the company's real business & basic numbers.
      2) Detects exact story topic + Positive/Negative sentiment with distinct movement/lighting.
      3) Generates a non-repeating photorealistic scene via Cloudflare Workers AI
         (falling back safely to Pexels -> Pixabay -> Wikimedia CC0 -> Editorial Canvas).
      4) Applies the clean frosted bottom-left editorial news card with structured details.
    """
    out_dir = output_dir or THUMB_DIR
    os.makedirs(out_dir, exist_ok=True)

    state = _load_used_photos_state()
    used_ids_set = set(state.get("used_ids") or [])
    used_scenes_set = set(state.get("used_scenes") or [])

    eff_sentiment = detect_thumbnail_sentiment(
        company_name=company_name,
        headline=headline,
        badge_text=badge_text,
        sub_info=sub_info,
        pills=pills,
        sentiment=sentiment,
    )
    eff_topic = detect_story_topic(
        badge_text=badge_text,
        headline=headline,
        company_name=company_name,
        sub_info=sub_info,
        pills=pills,
        topic=topic,
    )

    screener_ctx = {}
    if eff_topic in ("orders", "results", "share_news", "ipo_review", "ipo_drhp", "ipo_gmp", "corporate_actions"):
        screener_ctx = _fetch_screener_company_context(company_name)

    sector_key, queries, relevance_words, seed_int = _detect_sector_and_queries(
        company_name, headline, badge_text, sub_info, slug_id, screener_ctx=screener_ctx
    )

    photo_img = None
    photo_id = ""
    used_q = ""
    scene_key = ""
    src_label = "EditorialCanvas"
    used_ai_story = False

    # 1. PRIMARY: Cloudflare Workers AI Dual-Movement Story Scene
    _cf_acc_now = (os.getenv("CF_ACCOUNT_ID") or os.getenv("CLOUDFLARE_ACCOUNT_ID") or CF_ACCOUNT_ID or "").strip("\"' ")
    _cf_tok_now = (os.getenv("CF_API_TOKEN") or os.getenv("CLOUDFLARE_API_TOKEN") or os.getenv("CF_AI_TOKEN") or CF_API_TOKEN or "").strip("\"' ")
    if ENABLE_CF_AI_THUMBS and ((_cf_acc_now and _cf_tok_now) or CF_AI_THUMB_WORKER_URL):
        ai_prompt, scene_key = build_story_ai_prompt(
            topic=eff_topic,
            sentiment=eff_sentiment,
            sector_key=sector_key,
            company_name=company_name,
            screener_ctx=screener_ctx,
            seed_int=seed_int,
            used_scenes_set=used_scenes_set,
        )
        photo_img, photo_id = _generate_cf_workers_ai_photo(ai_prompt)
        if photo_img is not None:
            src_label = "CloudflareAI"
            used_ai_story = True
            used_q = scene_key

    # 2. FALLBACK 1: Pexels Official API
    if photo_img is None:
        photo_img, photo_id, used_q = _fetch_pexels_copyright_free_photo(
            queries, sector_key, relevance_words, used_ids_set, seed_int
        )
        if photo_img is not None:
            src_label = "Pexels"

    # 3. FALLBACK 2: Pixabay Official API
    if photo_img is None:
        photo_img, photo_id, used_q = _fetch_pixabay_copyright_free_photo(
            queries, sector_key, relevance_words, used_ids_set, seed_int
        )
        if photo_img is not None:
            src_label = "Pixabay"

    # 4. FALLBACK 3: Wikimedia Commons CC0/PD
    if photo_img is None:
        photo_img, photo_id, used_q = _fetch_wikimedia_cc0_photo(
            queries, sector_key, relevance_words, used_ids_set, seed_int
        )
        if photo_img is not None:
            src_label = "WikimediaCC0"

    # 5. FALLBACK 4: Relax Pexels anti-repeat if exhausted
    if photo_img is None and len(used_ids_set) > 20:
        photo_img, photo_id, used_q = _fetch_pexels_copyright_free_photo(
            queries, sector_key, relevance_words, set(), seed_int + 99
        )
        if photo_img is not None:
            src_label = "Pexels(recycled)"

    if photo_img is not None:
        base = photo_img if used_ai_story else _cover_crop_16x9(photo_img)
        _record_used_photo(photo_id, used_q, scene_key=scene_key)
    else:
        base, photo_id = _build_original_editorial_fallback(
            seed_int, sector_key=sector_key, sentiment=eff_sentiment
        )
        _record_used_photo(photo_id, queries[0] if queries else sector_key, scene_key=scene_key)

    print(
        f"   🖼️ [Thumb] Topic={eff_topic} | Sentiment={eff_sentiment} | Sector={sector_key} | "
        f"Source={src_label} | Scene={scene_key or used_q or sector_key}"
    )

    final_img = _compose_clean_editorial_card_overlay(
        base_img=base,
        company_name=company_name,
        badge_text=badge_text,
        sub_info=sub_info,
        exchange=exchange,
        pills=pills,
        topic=eff_topic,
        sentiment=eff_sentiment,
        screener_ctx=screener_ctx,
    )

    safe_slug = re.sub(r"[^a-zA-Z0-9_\-]+", "_", str(slug_id or "thumb")).strip("_")[:60] or "thumb"
    out_fmt = (os.getenv("THUMB_OUTPUT_FORMAT") or THUMB_OUTPUT_FORMAT or "jpeg").strip().lower()
    max_bytes = THUMB_MAX_KB * 1024

    if out_fmt == "webp":
        out_path = os.path.join(out_dir, f"thumb_{safe_slug}.webp")
        best_bytes = b""
        for q in (78, 72, 66, 60):
            buf = io.BytesIO()
            final_img.save(buf, format="WEBP", quality=q, method=6)
            best_bytes = buf.getvalue()
            if len(best_bytes) <= max_bytes:
                break
        with open(out_path, "wb") as f_out:
            f_out.write(best_bytes)
        print(f"   📦 [Thumb] Saved WebP {THUMB_W}x{THUMB_H} -> {len(best_bytes)/1024:.1f} KB ({out_path})")
        return out_path

    # Default: PageSpeed-Optimized Progressive JPEG (100% compatible with web_publisher.py, WhatsApp & Google Discover 1280x720)
    out_path = os.path.join(out_dir, f"thumb_{safe_slug}.jpg")
    best_bytes = b""
    used_q = 76
    for q in (76, 72, 68, 64, 60):
        buf = io.BytesIO()
        final_img.save(buf, format="JPEG", quality=q, subsampling="4:2:0", optimize=True, progressive=True)
        best_bytes = buf.getvalue()
        used_q = q
        if len(best_bytes) <= max_bytes:
            break
    with open(out_path, "wb") as f_out:
        f_out.write(best_bytes)
    print(f"   📦 [Thumb] Saved Optimized JPEG (q={used_q}, 4:2:0) {THUMB_W}x{THUMB_H} -> {len(best_bytes)/1024:.1f} KB ({out_path})")
    return out_path
