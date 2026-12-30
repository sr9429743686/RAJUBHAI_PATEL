import os
import re
import json
import html
import time
import difflib
import hashlib
import io
import sqlite3
import zipfile
import subprocess
import urllib.parse
import xml.etree.ElementTree as ET
from collections import deque
from email.utils import parsedate_to_datetime
from datetime import datetime, timezone, timedelta

import requests
from google import genai
from google.genai import types

from web_publisher import (
    fetch_existing_posts,
    publish_multilingual_to_website,
)

try:
    from news_photo_thumb import create_editorial_news_thumbnail
except ImportError:
    create_editorial_news_thumbnail = None


# ==============================================================================
# 1. CONFIGURATION
# ==============================================================================
IST_TZ = timezone(timedelta(hours=5, minutes=30))
ACTIVE_MODEL = os.environ.get("GEMINI_MODEL", "gemini-3.5-flash-lite").strip('"\' ')
GEMINI_MAX_PER_MINUTE = int(os.environ.get("GEMINI_MAX_PER_MINUTE", "14"))
GEMINI_MAX_PER_DAY = int(os.environ.get("GEMINI_MAX_PER_DAY", "499"))
GEMINI_STATE_FILE = ".gemini_quota_state.json"

SITE_BASE_URL = (os.environ.get("SITE_BASE_URL") or "https://marketmunafa.com").strip('"\' ').rstrip("/")
SITE_LOGO_URL = os.environ.get("SITE_LOGO_URL", f"{SITE_BASE_URL}/logo.png").strip('"\' ')
AUTHOR_NAME = os.environ.get("AUTHOR_NAME", "Sachin Patel").strip('"\' ')

ALL_SUPPORTED_LANGS = ("en", "gu", "hi", "ta", "te")
_env_langs = [x.strip().lower() for x in os.environ.get("PUBLISH_LANGS", "en,hi").split(",") if x.strip()]
ACTIVE_LANGS = tuple(lc for lc in ALL_SUPPORTED_LANGS if lc in _env_langs) or ALL_SUPPORTED_LANGS
if "en" not in ACTIVE_LANGS:
    ACTIVE_LANGS = ("en",) + ACTIVE_LANGS

# STRICT IMPORTANT-NEWS-ONLY CAPS (Prevents 300-400 daily filing floods; keeps 8-10 top stories at ~100 words each!)
MIN_MARKET_CAP_CR = float(os.environ.get("MIN_MARKET_CAP_CR", "2000.0"))
RESULT_DATE_MIN_MCAP_CR = float(os.environ.get("RESULT_DATE_MIN_MCAP_CR", "20000.0"))  # Only Large-Cap result date notices
MAX_RESULT_DATE_ITEMS_PER_DAY = int(os.environ.get("MAX_RESULT_DATE_ITEMS_PER_DAY", "3"))
MAX_NEW_ITEMS_PER_RUN = int(os.environ.get("MAX_NEW_ITEMS_PER_RUN", "6"))
MAX_ITEMS_IN_DAILY_POST = int(os.environ.get("MAX_ITEMS_IN_DAILY_POST", "10"))
MIN_CARD_WORDS = 55  # Ensures ~85-115 word reporter-style explanation per story for Google News/Discover SEO
MAX_FIX_ROUNDS = 3

# Dedicated Standalone Breaking Posts — MAX 3 BEST LARGE-CAP / MEGA POLICY STORIES / DAY (PERMANENT URLS!)
# All other verified stock/SEBI/RBI/PIB updates stay inside the SINGLE Daily All-in-One Market News post (with LOCKED daily URL!).
ENABLE_STANDALONE_POSTS = os.environ.get("ENABLE_STANDALONE_POSTS", "true").lower() == "true"
MAX_STANDALONE_POSTS_PER_DAY = int(os.environ.get("MAX_STANDALONE_POSTS_PER_DAY", "3"))
MAX_STANDALONE_POSTS_PER_RUN = int(os.environ.get("MAX_STANDALONE_POSTS_PER_RUN", "3"))
STANDALONE_LARGE_CAP_MIN_CR = float(os.environ.get("STANDALONE_LARGE_CAP_MIN_CR", "20000.0"))
STANDALONE_MIN_DEAL_CR = float(os.environ.get("STANDALONE_MIN_DEAL_CR", "500.0"))
DAILY_LAYOUT_VERSION = 17      # Fixed once-per-day slug: today-share-news-DD-MM-YYYY
STANDALONE_LAYOUT_VERSION = 16 # Large-Cap-ONLY + Major Policy Standalone (excluded from combined digest)
MIN_STANDALONE_SOURCE_CHARS = int(os.environ.get("MIN_STANDALONE_SOURCE_CHARS", "220"))
FORCE_REFRESH = os.environ.get("FORCE_REFRESH", "false").lower() == "true"
FORCE_NEW_SLUG = os.environ.get("FORCE_NEW_SLUG", "false").lower() == "true"

SEEN_DB_FILE = os.environ.get("MARKET_NEWS_DB", "market_news_seen.sqlite3")
DAILY_STATE_FILE = os.environ.get("DAILY_MARKET_NEWS_STATE", ".daily_market_news_state.json")
POST_TO_WEBSITE = os.environ.get("POST_TO_WEBSITE", "true").lower() == "true"

HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36",
    "Accept": "application/xml,text/xml,application/rss+xml,application/json,text/html,*/*;q=0.8",
    "Accept-Language": "en-IN,en;q=0.9",
}

SCRIPT_RANGES = {
    "gu": r"\u0A80-\u0AFF",
    "hi": r"\u0900-\u097F",
    "ta": r"\u0B80-\u0BFF",
    "te": r"\u0C00-\u0C7F",
}
ARABIC_URDU_RE = re.compile(r"[\u0600-\u06FF\u0750-\u077F\u08A0-\u08FF\uFB50-\uFDFF\uFE70-\uFEFF]")
UNSUPPORTED_SCRIPT_RE = re.compile(r"[\u0980-\u0A7F\u0B00-\u0B7F\u0C80-\u0D7F\u0400-\u04FF\u4E00-\u9FFF]")
# Detects corrupted AI token glitches like "एडjudfिकेशन" (Latin fused directly onto Indic letters/matras)
MIXED_SCRIPT_WORD_RE = re.compile(r"\S*(?:[A-Za-z][\u0900-\u0CFF]|[\u0900-\u0CFF][A-Za-z])\S*")
STRICT_ZERO_AI_BOT_RE = re.compile(
    r"(?:\b(?:ai|a\.i\.|bot|bots|chatbot|chatgpt|openai|gemini|claude|llm|gpt|"
    r"artificial\s+intelligence|machine\s+learning|deep\s+learning|neural\s+network|"
    r"auto[\s-]*generated|auto[\s-]*published|automated|automation|algorithms?|algorithmic|"
    r"robotic|robots?|ai[\s-]*powered|ai[\s-]*driven|language\s+model|scrapers?|scraping|rss\s+feed)\b|"
    r"બોટ|એઆઈ|એ\.આઈ\.|ઓટોમેટેડ|ઓટો-જનરેટેડ|રોબોટિક|રોબોટ|અલ્ગોરિધમ|મશીન\s+દ્વારા|કૃત્રિમ\s+બુદ્ધિ|ચેટજીપીટી|જેમિની|"
    r"बॉट|एआई|ए\.आई\.|ऑटोमेटेड|ऑटो-जेनरेटेड|रोबोटिक|रोबोट|एल्गोरिदम|मशीन\s+द्वारा|कृत्रिम\s+बुद्धिमत्ता|चैटजीपीटी|जेमिनी)",
    flags=re.IGNORECASE,
)
# Rejects robotic AI/bot headline & meta templates ("X: Y & Z Updated", "Overhaul", "Inspection Findings", "released a detailed")
ROBOTIC_TITLE_RE = re.compile(
    r"(\boverhaul\b|\binspection\s+findings\b|\brules?\s+updated\b|\bkey\s+decisions?\s+taken\b|"
    r":\s*market\s+news\b|:\s*key\s+updates\b|\bmarket\s+updates\s+today\b|"
    r"\bcomprehensive\s+review\b|\badjudication\s+order:|\bbuy-?up\b|"
    r"\bunder\s+sebi\s+(?:rules?|norms?|regulations?)\b|\bdiscloses?\s+stake\s+shift\b|\bstake\s+shift\b|"
    r"\bin\s+promoter\s+buy-?up\b|\bkey\s+market\s+moves\b|"
    r"વિગતવાર\s+આદેશ|મહત્વપૂર્ણ\s+નિર્ણયો\s+જાહેર|SEBI\s+ના\s+નિયમો\s+હેઠળ|"
    r"विस्तृत\s+आदेश|अहम\s+फैसले\s+जारी|SEBI\s+नियमों\s+के\s+तहत)",
    flags=re.I,
)
WEAK_BORING_TITLE_RE = re.compile(
    r"(\bstock\s+updates?\b|\bshare\s+updates?\b|\bmarket\s+round-?up\b|\bdaily\s+market\s+news\b|"
    r"\btoday'?s\s+stock\s+market\s+news\b|\blatest\s+stock\s+updates?\b|"
    r"આજના\s+શેરબજાર\s+સમાચાર|આજના\s+સ્ટોક\s+અપડેટ્સ|आज\s+के\s+शेयर\s+बाजार\s+समाचार|आज\s+के\s+स्टॉक\s+अपडेट्स)",
    flags=re.I,
)
ROBOTIC_META_RE = re.compile(
    r"(\bhas\s+released\s+a\s+detailed\b|\breleased\s+a\s+detailed\b|\bcomprehensive\b|"
    r"\bhere\s+is\s+a\b|\bread\s+(?:full|complete|more)\b|\bcheck\s+(?:out|full)\b|"
    r"\bin\s+this\s+(?:article|post|report)\b|\bvarious\s+(?:discrepancies|updates|decisions)\b|"
    r"\bmultiple\s+discrepancies\b|\bseveral\s+key\s+updates\b|"
    r"આ\s+(?:લેખમાં|પોસ્ટમાં)|વિગતવાર\s+આદેશ\s+જારી|विस्तृत\s+आदेश\s+जारी|इस\s+(?:लेख|पोस्ट)\s+में)",
    flags=re.I,
)
INDIC_DIGIT_TRANS = str.maketrans({
    chr(base + d): str(d)
    for base in [0x0966, 0x0AE6, 0x0BE6, 0x0C66]
    for d in range(10)
})

DANGLING_META_ENDINGS = {
    "for", "of", "the", "a", "an", "to", "in", "on", "at", "by", "from", "with",
    "and", "or", "worth", "under", "as", "into", "over", "across", "via", "about",
    "major", "new", "indian", "latest", "key", "fresh", "official", "today", "several",
}

MARKET_CAP_CACHE = {}


# ==============================================================================
# 2. ALL 21 OFFICIAL 100% LEGAL FEEDS (BSE + NSE + SEBI + RBI + PIB)
# ==============================================================================
OFFICIAL_FEEDS = [
    # --- BSE Official Feeds (Result Date/Board Meeting notifications ALLOWED; Actual Results & Orders excluded) ---
    {"name": "BSE Announcements",      "url": "https://www.bseindia.com/data/xml/announcements.aspx",                "scope": "stock", "priority": 90},
    {"name": "BSE Corporate Actions",  "url": "https://www.bseindia.com/data/XML/CorpActionFeed.aspx",               "scope": "stock", "priority": 86},
    {"name": "BSE Board Meetings",     "url": "https://beta.bseindia.com/Data/XML/BoardMeetingsFeed.xml",            "scope": "stock", "priority": 80},
    {"name": "BSE Notices",            "url": "https://www.bseindia.com/data/xml/notices.xml",                       "scope": "reg",   "priority": 84},
    {"name": "BSE Sensex Updates",     "url": "https://www.bseindia.com/data/xml/sensexrss.xml",                     "scope": "reg",   "priority": 78},
    # --- NSE Official Feeds (Result Date/Board Meeting notifications ALLOWED; Actual Results, Orders & routine Insider/Shareholding excluded) ---
    {"name": "NSE Announcements",      "url": "https://nsearchives.nseindia.com/content/RSS/Online_announcements.xml", "scope": "stock", "priority": 90},
    {"name": "NSE Corporate Actions",  "url": "https://nsearchives.nseindia.com/content/RSS/Corporate_action.xml",     "scope": "stock", "priority": 86},
    {"name": "NSE Daily Buyback",      "url": "https://nsearchives.nseindia.com/content/RSS/Daily_Buyback.xml",        "scope": "stock", "priority": 85},
    {"name": "NSE Board Meetings",     "url": "https://nsearchives.nseindia.com/content/RSS/Board_Meetings.xml",       "scope": "stock", "priority": 80},
    {"name": "NSE Circulars",          "url": "https://nsearchives.nseindia.com/content/RSS/Circulars.xml",            "scope": "reg",   "priority": 82},
    # --- Official Regulators (SEBI & RBI) ---
    {"name": "SEBI Official",          "url": "https://www.sebi.gov.in/sebirss.xml",                                 "scope": "reg",   "priority": 94},
    {"name": "RBI Press Releases",     "url": "https://rbi.org.in/pressreleases_rss.xml",                            "scope": "reg",   "priority": 92},
    {"name": "RBI Notifications",      "url": "https://rbi.org.in/notifications_rss.xml",                            "scope": "reg",   "priority": 90},
    # --- Government of India Trade Deals & Policy (PIB Public Domain) ---
    {"name": "PIB India Policy",       "url": "https://www.pib.gov.in/RssMain.aspx?ModId=6&Lang=1&Regid=3",          "scope": "macro", "priority": 91},
]


# ==============================================================================
# 3. HIGH-IMPACT NEWS FILTERS & ANTI-AI / SEBI SAFETY RULES
# ==============================================================================
# ALLOWED: Upcoming Result Date / Board Meeting Intimation (Notification of when results will be declared)
RESULT_DATE_INTIMATION_RE = re.compile(
    r"\b("
    r"board\s+meeting\s+(?:intimation|notice|to\s+be\s+held|is\s+scheduled|will\s+be\s+held|scheduled\s+(?:on|to\s+be))|"
    r"intimation\s+of\s+(?:the\s+)?(?:date\s+of\s+)?board\s+meeting|"
    r"meeting\s+of\s+the\s+board\s+of\s+directors[^\.]{0,120}(?:scheduled\s+on|will\s+be\s+held|to\s+be\s+held)|"
    r"prior\s+intimation\s+under\s+regulation\s+29|"
    r"to\s+(?:inter[- ]?alia\s+)?consider\s+and\s+approve\s+(?:the\s+)?(?:unaudited|audited|standalone|consolidated|financial)"
    r")\b",
    flags=re.I,
)

# STRICT EXCLUSION 1: Orders Won / Contracts Received (handled by separate Order Wins bot!)
EXCLUDED_ORDER_RE = re.compile(
    r"\b("
    r"work\s+order|purchase\s+order|supply\s+order|service\s+order|export\s+order|repeat\s+order|"
    r"epc\s+contract|epc\s+order|letter\s+of\s+award|letter\s+of\s+intent|letter\s+of\s+acceptance|"
    r"\bloa\b|l1\s+bidder|lowest\s+bidder|bagged\s+(?:an?\s+)?(?:order|contract|project)|"
    r"awarded\s+(?:an?\s+)?(?:order|contract|project)|receipt\s+of\s+(?:work\s+|purchase\s+|supply\s+)?order|"
    r"order\s+win|order\s+book|received\s+(?:an?\s+)?(?:work\s+|purchase\s+|supply\s+)?(?:order|contract|loa)|"
    r"new\s+order|mega\s+order|domestic\s+order|international\s+order|order\s+worth"
    r")\b",
    flags=re.I,
)

# STRICT EXCLUSION 2: Actual Declared Financial / Quarterly Results (handled by separate Results bot!)
EXCLUDED_DECLARED_RESULT_RE = re.compile(
    r"\b("
    r"outcome\s+of\s+(?:the\s+)?board\s+meeting[^\.]{0,180}(?:financial\s+results?|quarterly\s+results?|unaudited|audited)|"
    r"submission\s+of\s+(?:unaudited|audited|standalone|consolidated)?\s*financial\s+results?|"
    r"limited\s+review\s+report|independent\s+auditor['’]?s\s+(?:review\s+)?report|"
    r"statement\s+of\s+(?:unaudited|audited)\s+(?:standalone|consolidated\s+)?financial\s+results?|"
    r"approved\s+(?:the\s+)?(?:unaudited|audited)\s+(?:standalone|consolidated\s+)?financial\s+results?|"
    r"financial\s+results?\s+for\s+the\s+(?:quarter|half\s+year|nine\s+months|year)\s+ended|"
    r"quarterly\s+results?\s+for\s+the\s+quarter\s+ended|q[1-4]\s*fy\s*\d{2}\s+results?|"
    r"net\s+profit\s+(?:rises?|jumps?|surges?|falls?|drops?|slips?|declines?|up|down)|"
    r"consolidated\s+net\s+profit|standalone\s+net\s+profit"
    r")\b",
    flags=re.I,
)


def is_result_date_intimation(text: str, feed_name: str = "") -> bool:
    """True when the filing is an UPCOMING Result Date / Board Meeting notification (ALLOWED!)."""
    s = str(text or "")
    if re.search(r"\b(outcome\s+of\s+(?:the\s+)?board\s+meeting|limited\s+review\s+report|submission\s+of\s+(?:unaudited|audited)?\s*financial\s+results?|approved\s+the\s+(?:unaudited|audited))\b", s, flags=re.I):
        return False
    if RESULT_DATE_INTIMATION_RE.search(s):
        return True
    if "board meetings" in str(feed_name or "").lower() and re.search(r"\b(result|dividend|bonus|split|buyback|fund\s+rais)\b", s, flags=re.I):
        return True
    return False


def is_excluded_order_or_declared_result(text: str, feed_name: str = "") -> bool:
    """
    Blocks ONLY:
      1) Orders won / contracts received (handled by separate Order Wins bot)
      2) Actual declared Quarterly/Financial Results (handled by separate Results bot)
    ALLOWS upcoming Result Date / Board Meeting notifications!
    """
    s = str(text or "")
    fn_low = str(feed_name or "").lower()
    if "financial results" in fn_low:
        return True
    if EXCLUDED_ORDER_RE.search(s):
        return True
    # Upcoming result-date / board-meeting notifications are explicitly ALLOWED
    if is_result_date_intimation(s, feed_name=feed_name):
        return False
    if EXCLUDED_DECLARED_RESULT_RE.search(s):
        return True
    if re.search(r"\b(financial\s+results?|quarterly\s+results?)\b", s, flags=re.I):
        return True
    return False


STOCK_HIGH_IMPACT_RE = re.compile(
    r"\b("
    r"ipo|drhp|rhp|fpo|ofs|offer\s+for\s+sale|new\s+listing|listing\s+of\s+(?:equity|shares)|"
    r"qip|qualified\s+institutional|preferential\s+issue|rights\s+issue|fund\s+rais(?:ing|e)|"
    r"bonus\s+issue|stock\s+split|sub-?division\s+of\s+(?:equity\s+)?shares|buyback|special\s+dividend|interim\s+dividend|final\s+dividend|"
    r"merger|demerger|amalgamation|scheme\s+of\s+arrangement|acquisition|acquire|takeover|joint\s+venture|strategic\s+partnership|"
    r"new\s+(?:plant|facility|manufacturing\s+unit)\s+(?:launch|commission)|"
    r"reclassification|amfi|nifty\s*50|nifty\s*next|sensex|msci|ftse|index\s+(?:inclusion|exclusion|rebalanc)|"
    r"usfda|drug\s+approval|capacity\s+expansion|commercial\s+production|"
    r"sebi\s+order|nclt|court\s+order|open\s+offer|delisting|bulk\s+deal|block\s+deal|"
    r"penalty|fine\s+imposed|tax\s+demand|gst\s+demand|show\s+cause"
    r")\b",
    flags=re.I,
)

STOCK_ROUTINE_NOISE_RE = re.compile(
    r"\b("
    r"loss\s+of\s+share|duplicate\s+share|trading\s+window|newspaper\s+publication|"
    r"regulation\s+74\(5\)|regulation\s+39|reconciliation\s+of\s+share\s+capital|scrutinizer|voting\s+results|"
    r"postal\s+ballot|notice\s+of\s+agm|notice\s+of\s+egm|esop|esos|employee\s+stock|registered\s+office|"
    r"compliance\s+certificate|investor\s+complaints|corporate\s+governance\s+report|"
    r"audio\s+recording|video\s+recording|transcript\s+of|analyst\s+meet|investor\s+meet|investor\s+presentation|"
    r"schedule\s+of\s+analyst|intimation\s+of\s+schedule|iepf|unclaimed\s+dividend|"
    r"re-?lodgement|change\s+of\s+address|change\s+of\s+rta|sme\s+ipo|emerge\s+platform|"
    r"credit\s+rating\s+reaffirm|reaffirmation\s+of\s+credit\s+rating|dematerialisation|"
    r"appointment\s+of\s+(?:company\s+secretary|independent\s+director|secretarial\s+auditor|internal\s+auditor)|"
    r"resignation\s+of\s+(?:company\s+secretary|independent\s+director)|change\s+in\s+directorate|"
    r"commercial\s+paper|non-?convertible\s+debenture|\bncd\b|redemption\s+of\s+debenture|interest\s+payment|"
    r"sast\s+regulations?|regulation\s+29\(1\)|regulation\s+29\(2\)|regulation\s+31|pledge|encumbrance|inter-?se\s+transfer|"
    r"clarification\s+on\s+price|spurt\s+in\s+volume|movement\s+in\s+price|"
    r"\bxbrl\b|xbrl\s+(?:filing|format|module|submission|utility)|submission\s+in\s+xbrl"
    r")\b",
    flags=re.I,
)


def is_minor_tax_or_penalty_noise(blob: str) -> bool:
    """Blocks routine small GST/tax/customs penalties (under ₹5 Cr, e.g. ₹2 Lakh / ₹15 Lakh) that clutter daily feeds."""
    s = str(blob or "")
    if not re.search(r"\b(gst|tax\s+demand|income\s+tax|customs|excise|penalty|fine\s+imposed|show\s+cause)\b", s, flags=re.I):
        return False
    cr_vals = [float(m.group(1).replace(",", "")) for m in re.finditer(r"(?:₹|rs\.?|inr)\s*([0-9,]+(?:\.[0-9]+)?)\s*(?:crores?|cr\b)", s, flags=re.I)]
    if any(v >= 5.0 for v in cr_vals):
        return False
    if cr_vals and max(cr_vals) < 5.0:
        return True
    if re.search(r"(?:₹|rs\.?|inr)\s*[0-9,]+(?:\.[0-9]+)?\s*(?:lakhs?|lacs?|thousands?)\b", s, flags=re.I):
        return True
    return False


def score_news_importance(scope: str, category: str, cap_label: str, mcap_cr: float, blob: str) -> int:
    """Ranks stories strictly by real investor importance so only the top 8-10 stories make today's post."""
    s = str(blob or "")
    if scope == "reg" and re.search(r"\bsebi\b", s, flags=re.I):
        return 145 if re.search(r"\bboard\s+meeting\b", s, flags=re.I) else 130
    if scope in ("reg", "macro"):
        return 125
    cap_bonus = 24 if (cap_label == "Large Cap" or mcap_cr >= 20000) else (12 if (cap_label == "Mid Cap" or mcap_cr >= 5000) else 0)
    if re.search(r"\b(bonus\s+issue|stock\s+split|sub-?division|buyback|merger|demerger|amalgamation|usfda|open\s+offer|delisting)\b", s, flags=re.I):
        return 112 + cap_bonus
    if category == "IPO & New Listing" or re.search(r"\b(acquisition|takeover|joint\s+venture|qip|rights\s+issue|capacity\s+expansion|nifty\s*50|sensex|msci)\b", s, flags=re.I):
        return 98 + cap_bonus
    if category == "Result Date / Board Meeting":
        return 76 + cap_bonus
    return 82 + cap_bonus

REG_HIGH_IMPACT_RE = re.compile(
    r"\b("
    r"ipo|drhp|rhp|draft\s+red\s+herring|listing\s+of|new\s+listing|delisting|migration\s+to\s+main\s+board|"
    r"nifty|sensex|index|reclassification|large\s*cap|mid\s*cap|small\s*cap|asm\b|gsm\b|circuit\s+filter|price\s+band|"
    r"f&o|futures\s+and\s+options|ban\s+period|settlement|t\+0|t\+1|margin|buyback|bonus|split|rights|merger|demerger|"
    r"sebi|rbi|repo\s+rate|mpc|monetary\s+policy|crr|slr|bank\s+rate|nbfc|forex|sgb|sovereign\s+gold\s+bond|"
    r"board\s+meeting|press\s+release|consultation\s+paper|framework|relaxation|demat|kyc|broker|algo|investor|lodr|icdr|"
    r"penalty|adjudication|order\s+in\s+the\s+matter|directions|circular|amendment|guidelines|mutual\s+fund|fpi|etf"
    r")\b",
    flags=re.I,
)

REG_ROUTINE_NOISE_RE = re.compile(
    r"\b("
    r"mock\s+trading|holiday|scheduled\s+maintenance|co-?operative\s+bank|sahakari\s+bank|"
    r"nagrik\s+bank|money\s+market\s+operations|t-?bill\s+auction|treasury\s+bills|"
    r"variable\s+rate\s+repo|vrr\s+auction|state\s+government\s+securities|weekly\s+statistical|"
    r"debt\s+segment\s+interest|redemption\s+of\s+ncd|commercial\s+paper|certificate\s+of\s+deposit"
    r")\b",
    flags=re.I,
)

PIB_MARKET_ECONOMY_RE = re.compile(
    r"\b("
    r"trade\s+(?:deal|agreement|pact|talks|deficit|surplus)|free\s+trade|\bfta\b|\bcepa\b|\becta\b|"
    r"bilateral\s+(?:trade|agreement|deal|mou|pact)|tariff|customs\s+duty|export\s+duty|import\s+duty|"
    r"cabinet\s+(?:approves|clearance|nod)|ccea|pli\s+scheme|production\s+linked|semiconductor|"
    r"defence\s+(?:deal|contract|acquisition|dac|procurement)|railway\s+project|highway\s+project|port\s+project|"
    r"renewable\s+energy|solar|green\s+hydrogen|ev\s+policy|electric\s+vehicle|telecom|5g|6g|spectrum|"
    r"gdp|inflation|cpi|wpi|iip|gst\s+collection|direct\s+tax|fdi|foreign\s+direct\s+investment|"
    r"disinvestment|psu|oil\s+and\s+gas|coal|mining|pharma|aviation|steel|textile|banking|rbi|sebi|ifsca"
    r")\b",
    flags=re.I,
)

NEGATIVE_SIGNAL_RE = re.compile(
    r"\b("
    r"penalty|fine\s+imposed|imposition\s+of\s+(?:fine|penalty)|levy\s+of\s+(?:fine|penalty)|"
    r"show\s+cause|adjudication\s+order|sebi\s+(?:order|bar|ban|restrain|warning|penalty)|"
    r"gst\s+(?:demand|order|notice|penalty)|tax\s+(?:demand|notice|penalty|order)|income\s+tax\s+(?:demand|notice|order)|"
    r"customs\s+(?:demand|order|penalty)|excise\s+(?:demand|order)|demand\s+order|demand\s+notice|"
    r"court\s+order|nclt|nclat|insolvency|cirp|default|downgrade|credit\s+rating\s+downgrade|"
    r"net\s+loss|loss\s+widened|profit\s+(?:falls?|drops?|slips?|declines?|plunges?|tumbles?)|"
    r"revenue\s+(?:falls?|drops?|declines?)|margin\s+(?:contracts?|falls?|pressure)|"
    r"cancellation\s+of\s+(?:order|contract)|termination\s+of\s+(?:order|contract)|foreclosure|"
    r"usfda\s+(?:warning|observation|form\s*483|import\s+alert|oai)|recall|plant\s+(?:shutdown|closure|fire|strike)|"
    r"promoter\s+(?:sells?|sold|offload|pledge|dispos)|stake\s+sale|delisting|asm\b|gsm\b|"
    r"ban\s+period|restriction|prohibit|suspend|suspension|resignation\s+of\s+(?:md|ceo|cfo|auditor)|"
    r"export\s+(?:ban|duty\s+hike)|tariff\s+hike|anti-?dumping|windfall\s+tax|rate\s+hike|inflation\s+rises"
    r")\b",
    flags=re.I,
)

# Routine SEBI notices that should NOT even clutter the Daily Round-Up (non-market-wide admin/small notices)
SEBI_ROUTINE_ADMIN_NOISE_RE = re.compile(
    r"\b("
    r"mock\s+trading|holiday|scheduled\s+maintenance|informal\s+guidance|"
    r"recovery\s+certificate|corrigendum\s+to\s+tender|tender\s+notice|recruitment|"
    r"internship|empane?lment|list\s+of\s+debarred|public\s+notice\s+for\s+sale\s+of\s+propert|"
    r"e-?auction\s+notice|caution\s+notice\s+regarding\s+unregistered|investor\s+awareness\s+program|"
    r"settlement\s+order\s+in\s+respect\s+of|adjudication\s+order\s+in\s+the\s+matter\s+of\s+inspection|"
    r"adjudication\s+order\s+in\s+respect\s+of|order\s+in\s+the\s+matter\s+of\s+front\s+running"
    r")\b",
    flags=re.I,
)

# Standalone SEBI: ONLY market-wide retail/investor blockbusters (Board Meetings & major IPO/MF/F&O/Demat rule changes)
STANDALONE_SEBI_MEGA_RE = re.compile(
    r"\b("
    r"board\s+meeting|sebi\s+board\s+(?:approves?|clears?|decides?|decisions?)|"
    r"sme\s+ipo|ipo\s+(?:rules?|norms?|framework|allotment|timeline|price\s+band)|"
    r"mutual\s+fund\s+(?:ter|expense\s+ratio|rules?|norms?|framework|categorisation)|"
    r"f&o\s+(?:rules?|norms?|lot\s+size|expiry|margin|framework)|futures\s+and\s+options\s+(?:rules?|norms?|framework)|"
    r"t\+0\s+settlement|instant\s+settlement|upi\s+block|asba\s+for\s+secondary|"
    r"fpi\s+(?:disclosure|rules?|norms?|framework)|gold\s+etf|silver\s+etf"
    r")\b",
    flags=re.I,
)

STANDALONE_SEBI_BLOCK_RE = re.compile(
    r"\b("
    r"adjudication\s+order|inspection|recovery\s+certificate|settlement\s+order|"
    r"show\s+cause|warning\s+letter|informal\s+guidance|consultation\s+paper|"
    r"draft\s+circular|public\s+comments|tender|recruitment|e-?auction|"
    r"cancellation\s+of\s+certificate|suspension\s+of\s+certificate|broker\s+registration|"
    r"extension\s+of\s+timeline|corrigendum|addendum|clarification\s+on\s+reporting"
    r")\b",
    flags=re.I,
)

# Standalone Large-Cap Stocks: ONLY truly mega investor catalysts (Bonus, Split, Buyback, Mega M&A, Mega Order >= ₹500 Cr, USFDA, Mega Results)
STANDALONE_MEGA_CORPORATE_RE = re.compile(
    r"\b("
    r"bonus\s+issue|stock\s+split|sub-?division\s+of\s+(?:equity\s+)?shares|share\s+buyback|\bbuyback\b|"
    r"merger|demerger|amalgamation|scheme\s+of\s+arrangement|open\s+offer|delisting|"
    r"usfda\s+(?:approval|final\s+approval|warning\s+letter|import\s+alert|oai)"
    r")\b",
    flags=re.I,
)

STANDALONE_VALUE_TRIGGER_RE = re.compile(
    r"\b("
    r"acquisition|acquire|takeover|joint\s+venture|prepayment|debt\s+repayment|capex|expansion|qip|rights\s+issue"
    r")\b",
    flags=re.I,
)

STANDALONE_TRIVIAL_STOCK_RE = re.compile(
    r"\b("
    r"esop|esos|employee\s+stock|allotment\s+of\s+(?:equity\s+)?shares\s+under\s+esop|"
    r"commercial\s+paper|ncd|non-?convertible\s+debenture|redemption\s+of\s+debenture|"
    r"interest\s+payment|record\s+date\s+for\s+interest|credit\s+rating\s+reaffirm|"
    r"regulation\s+29|regulation\s+31|reg\.?\s*29|reg\.?\s*31|sast\s+regulations?|"
    r"pledge|encumbrance|release\s+of\s+pledge|creation\s+of\s+pledge|invocation\s+of\s+pledge|"
    r"inter-?se\s+transfer|promoter\s+(?:buy|sell|acquir|dispos|stake\s+change|open\s+market)|"
    r"insider\s+trading|pit\s+regulations?|continual\s+disclosure|substantial\s+acquisition|"
    r"gst\s+order|gst\s+demand|tax\s+demand|penalty\s+of\s+rs\.?\s*\d+\s*(?:lakh|thousand)|"
    r"routine\s+dividend|interim\s+dividend\s+record\s+date|board\s+meeting\s+intimation|"
    r"\bxbrl\b|xbrl\s+(?:filing|format|module|submission)"
    r")\b",
    flags=re.I,
)

BANNED_AI_AND_SEBI_PHRASES = [
    "delve into", "tapestry", "in conclusion", "in summary", "game-changer",
    "testament to", "ever-evolving", "pivotal moment", "in a significant development",
    "in a major development", "further cementing", "marks a major milestone",
    "serving as a catalyst", "looking ahead,", "going forward,", "moving forward,",
    "moreover,", "furthermore,", "additionally,", "notably,", "crucially,",
    "in this article", "let's explore", "poised to benefit", "all eyes are on",
    "remains to be seen", "only time will tell", "it is worth noting", "it is crucial to note",
    "market observers note", "company officials confirmed", "analysts say", "experts believe",
    "sources say", "robust growth", "growth trajectory", "operational efficiency",
    "buy now", "strong buy", "sell now", "target price", "price target", "stop loss",
    "multibagger", "will surge", "will rally", "guaranteed profit", "should buy", "must buy",
    "ai-generated", "automated bot", "chatgpt", "gemini ai", "બોટ દ્વારા", "बॉट द्वारा",
    "ટાર્ગેટ પ્રાઇસ", "શેર વધશે", "મલ્ટીબેગર", "ખરીદી કરો",
    "टारगेट प्राइस", "शेयर भागेगा", "मल्टीबैगर", "खरीदारी करें",
    "વધુમાં,", "વધુમાં જણાવીએ તો", "તદુપરાંત", "આ ઉપરાંત,", "નોંધનીય છે કે",
    "ઉલ્લેખનીય છે કે", "એકંદરે,", "અંતમાં,", "આ લેખમાં", "ચાલો જાણીએ", "ચાલો નજર કરીએ",
    "બજારના નિરીક્ષકો", "નિષ્ણાતોનું માનવું છે", "બૌર્સીસ",
    "इसके अलावा", "इसके अतिरिक्त", "गौरतलब है कि", "उल्लेखनीय है कि",
    "निष्कर्ष के तौर पर", "संक्षेप में,", "कुल मिलाकर,", "अंत में,", "इस लेख में", "आइए जानते हैं",
    "बाजार पर्यवेक्षकों", "विशेषज्ञों का मानना है",
    "culminated", "market watchdog", "proceedings culminated", "underscore", "underscores",
    "unveiled", "spearheaded", "landscape", "amidst", "garnered", "leveraging", "fostering",
    "streamlining", "multifaceted", "synergy", "holistic", "seamless", "noteworthy",
    "aforementioned", "pursuant to", "intimated the bourses", "informed the exchange",
    "hereby informs", "delving", "paramount", "significant development",
    "નિયમનકારી સંસ્થા દ્વારા", "બૌર્સીસને જાણ", "એક્સચેન્જને જાણ કરી છે કે", "અનુસંધાને જાણ",
    "પ્રક્રિયા પૂર્ણ થઈ", "વિશ્વસનીય સૂત્રો", "અત્યંત મહત્વપૂર્ણ",
    "नियामक निकाय द्वारा", "एक्सचेंज को सूचित किया है कि", "विश्वसनीय सूत्रों", "महत्वपूर्ण मील का पत्थर",
    "முடிவாக கூறினால்", "குறிப்பிடத்தக்கது என்னவென்றால்",
    "ముగింపులో", "గమనించదగిన విషయం ఏమిటంటే",
    "buyup", "buy-up", "under sebi rules", "under sebi norms", "discloses stake shift",
    "xbrl", "xbrl module", "xbrl format", "xbrl મોડ્યુલ", "xbrl ફોર્મેટ", "xbrl मॉड्यूल", "xbrl फॉर्मेट",
    "પારદર્શિતા જાળવવાના હેતુથી", "નિયમનકારી અને કાનૂની માર્ગદર્શિકા", "માહિતી સુપરત કરી છે",
    "ઓપરેશનલ કાર્યક્ષમતામાં સુધારો", "લાંબા ગાળાના વિકાસ માટે મહત્વપૂર્ણ પગલું", "મહત્વપૂર્ણ સીમાચિહ્ન",
    "पारदर्शिता बनाए रखने के उद्देश्य से", "नियामक और कानूनी दिशानिर्देशों के अनुसार",
    "ऑपरेशनल दक्षता में सुधार", "दीर्घकालिक विकास के लिए महत्वपूर्ण कदम",
    "listing obligations and disclosure requirements", "disclosure under regulation 30",
    "read with schedule iii", "receipt of observation letters",
]

AUTO_CLEAN_PATTERNS = [
    (r"\bmoreover,\s*", ""),
    (r"\bfurthermore,\s*", ""),
    (r"\badditionally,\s*", ""),
    (r"\bnotably,\s*", ""),
    (r"\bcrucially,\s*", ""),
    (r"\bin conclusion,?\s*", ""),
    (r"\bin summary,?\s*", ""),
    (r"\blooking ahead,?\s*", ""),
    (r"\bgoing forward,?\s*", ""),
    (r"\bmoving forward,?\s*", ""),
    (r"\bbolsters\b", "adds to"),
    (r"\breinforces\b", "supports"),
    (r"\bentails\b", "covers"),
    (r"\ban\s+(Rs\.?|₹)", r"a \1"),
    (r"વધુમાં જણાવીએ તો,?\s*", ""),
    (r"નોંધનીય છે કે,?\s*", ""),
    (r"ઉલ્લેખનીય છે કે,?\s*", ""),
    (r"તદુપરાંત,?\s*", ""),
    (r"આ ઉપરાંત,?\s*", ""),
    (r"ચાલો જાણીએ,?\s*", ""),
    (r"ચાલો નજર કરીએ,?\s*", ""),
    (r"બૌર્સીસ", "શેરબજાર"),
    (r"इसके अलावा,?\s*", ""),
    (r"इसके अतिरिक्त,?\s*", ""),
    (r"गौरतलब है कि,?\s*", ""),
    (r"उल्लेखनीय है कि,?\s*", ""),
    (r"निष्कर्ष के तौर पर,?\s*", ""),
    (r"आइए जानते हैं,?\s*", ""),
    (r"त्रैमासिक", "तिमाही"),
    (r"\bmarket\s+watchdog\b", "SEBI"),
    (r"\bpursuant\s+to\s+regulation\s+30[^,\.]*,?\s*", ""),
    (r"\bamidst\b", "amid"),
    (r"\bunveiled\b", "announced"),
    (r"\bspearheaded\b", "led"),
    (r"\bculminated\s+in\b", "ended with"),
    (r"\bnoteworthy\b", "key"),
    (r"\baforementioned\b", "this"),
    (r"\bstreamlining\b", "simplifying"),
    (r"બૌર્સીસને", "શેરબજારને"),
]

LANG_UI = {
    "en": {
        "pos_sec_title": "Positive News & Key Triggers",
        "neg_sec_title": "Negative & Cautionary News",
        "pos_badge": "Positive",
        "neg_badge": "Negative",
        "th_impact": "Impact",
        "lbl_impact": "News Tone",
        "jump_pos": "Positive News",
        "jump_neg": "Negative News",
        "name": "English", "btn": "English", "in_lang": "en-IN",
        "font_css": "'Inter', 'Segoe UI', Roboto, Arial, sans-serif",
        "kicker": "Indian Stock Market Desk • Official NSE, BSE, SEBI, RBI & PIB Filings",
        "byline_prefix": "By", "updated_lbl": "Updated",
        "highlights_title": "Key Highlights Today",
        "table_title": "Today's Top Market Updates at a Glance",
        "th_entity": "Company / Authority", "th_cat": "Category", "th_headline": "Key Update", "th_source": "Source",
        "briefs_title": "Detailed News Briefs (Quick Facts)",
        "lbl_cat": "Category", "lbl_cap": "Cap / Segment", "lbl_source": "Official Source", "lbl_time": "Reported",
        "lbl_link": "View Official Filing / Release", "lbl_key_points": "Key Takeaways:", "sa_impact_default": "What This Means for Investors", "sa_roundup_lbl": "Read Today's Full Market News Round-Up",
        "faq_title": "Quick FAQs on Today's Market News", "q_prefix": "Q:",
        "also_read": "Also Read on Market Munafa",
        "orders_lbl": "Live Corporate Order Wins Tracker",
        "results_lbl": "Quarterly Results Dashboard",
        "live_lbl": "Live Market Screener (NSE/BSE)",
        "disclaimer_lbl": "Disclaimer",
        "disclaimer_txt": "This daily news round-up compiles verified official disclosures from NSE, BSE, SEBI, RBI, and PIB purely for informational and educational purposes. It is not SEBI-registered investment advice or a buy/sell call.",
    },
    "gu": {
        "pos_sec_title": "પોઝિટિવ ન્યૂઝ (સારા અને મજબૂત અપડેટ્સ)",
        "neg_sec_title": "નેગેટિવ અને સાવચેતીના ન્યૂઝ",
        "pos_badge": "પોઝિટિવ",
        "neg_badge": "નેગેટિવ",
        "th_impact": "અસર",
        "lbl_impact": "ન્યૂઝ પ્રકાર",
        "jump_pos": "પોઝિટિવ ન્યૂઝ",
        "jump_neg": "નેગેટિવ ન્યૂઝ",
        "name": "Gujarati", "btn": "ગુજરાતી", "in_lang": "gu-IN",
        "font_css": "'Noto Sans Gujarati', 'Inter', 'Segoe UI', Roboto, Arial, sans-serif",
        "kicker": "ભારતીય શેરબજાર ડેસ્ક • સત્તાવાર NSE, BSE, SEBI, RBI અને PIB અપડેટ્સ",
        "byline_prefix": "બાય", "updated_lbl": "અપડેટ:",
        "highlights_title": "આજના મુખ્ય હાઈલાઈટ્સ",
        "table_title": "એક નજરમાં આજના તમામ માર્કેટ ન્યૂઝ",
        "th_entity": "કંપની / સંસ્થા", "th_cat": "કેટેગરી", "th_headline": "મુખ્ય અપડેટ", "th_source": "સ્ત્રોત",
        "briefs_title": "વિગતવાર સમાચાર — ટૂંકી હકીકત",
        "lbl_cat": "કેટેગરી", "lbl_cap": "કેપ / સેગમેન્ટ", "lbl_source": "સત્તાવાર સ્ત્રોત", "lbl_time": "સમય",
        "lbl_link": "સત્તાવાર ફાઈલિંગ / રિલીઝ જુઓ", "lbl_key_points": "ખાસ મુદ્દા:", "sa_impact_default": "રોકાણકારો માટે આનો અર્થ શું થાય?", "sa_roundup_lbl": "આજના તમામ માર્કેટ ન્યૂઝ એકસાથે વાંચો",
        "faq_title": "આજના માર્કેટ ન્યૂઝ અંગે મુખ્ય સવાલો (FAQs)", "q_prefix": "પ્ર:",
        "also_read": "Market Munafa પર વધુ વાંચો",
        "orders_lbl": "લાઈવ કોર્પોરેટ ઓર્ડર ટ્રેકર",
        "results_lbl": "ક્વાર્ટરલી રિઝલ્ટ્સ ડેશબોર્ડ",
        "live_lbl": "લાઈવ માર્કેટ સ્ક્રીનર (NSE/BSE)",
        "disclaimer_lbl": "ડિસ્ક્લેમર",
        "disclaimer_txt": "આ દૈનિક ન્યૂઝ બ્રીફ માત્ર માહિતી અને શૈક્ષણિક હેતુ માટે NSE, BSE, SEBI, RBI અને PIB ના સત્તાવાર દસ્તાવેજો પર આધારિત છે. આ કોઈ SEBI-રજિસ્ટર્ડ રોકાણ કે ખરીદ-વેચાણની સલાહ નથી.",
    },
    "hi": {
        "pos_sec_title": "पॉजिटिव खबरें (मजबूत और सकारात्मक अपडेट्स)",
        "neg_sec_title": "नेगेटिव और सतर्कता वाली खबरें",
        "pos_badge": "पॉजिटिव",
        "neg_badge": "नेगेटिव",
        "th_impact": "असर",
        "lbl_impact": "खबर का रुख",
        "jump_pos": "पॉजिटिव खबरें",
        "jump_neg": "नेगेटिव खबरें",
        "name": "Hindi", "btn": "हिन्दी", "in_lang": "hi-IN",
        "font_css": "'Noto Sans Devanagari', 'Inter', 'Segoe UI', Roboto, Arial, sans-serif",
        "kicker": "भारतीय शेयर बाजार डेस्क • आधिकारिक NSE, BSE, SEBI, RBI व PIB अपडेट्स",
        "byline_prefix": "बाय", "updated_lbl": "अपडेट:",
        "highlights_title": "आज की बड़ी हाइलाइट्स",
        "table_title": "एक नज़र में आज की सभी बड़ी मार्केट खबरें",
        "th_entity": "कंपनी / संस्था", "th_cat": "कैटेगरी", "th_headline": "मुख्य अपडेट", "th_source": "स्रोत",
        "briefs_title": "विस्तृत समाचार — संक्षिप्त तथ्य",
        "lbl_cat": "कैटेगरी", "lbl_cap": "कैप / सेगमेंट", "lbl_source": "आधिकारिक स्रोत", "lbl_time": "समय",
        "lbl_link": "आधिकारिक फाइलिंग / रिलीज देखें", "lbl_key_points": "खास बातें:", "sa_impact_default": "निवेशकों के लिए इसका क्या मतलब है?", "sa_roundup_lbl": "आज की सभी बड़ी मार्केट खबरें एक साथ पढ़ें",
        "faq_title": "आज की मार्केट खबरों से जुड़े मुख्य सवाल (FAQs)", "q_prefix": "प्र:",
        "also_read": "Market Munafa पर यह भी पढ़ें",
        "orders_lbl": "लाइव कॉर्पोरेट ऑर्डर ट्रैकर",
        "results_lbl": "तिमाही नतीजे डैशबोर्ड",
        "live_lbl": "लाइव मार्केट स्क्रीनर (NSE/BSE)",
        "disclaimer_lbl": "डिस्क्लेमर",
        "disclaimer_txt": "यह दैनिक समाचार संकलन केवल जानकारी और शैक्षणिक उद्देश्य के लिए NSE, BSE, SEBI, RBI और PIB की आधिकारिक घोषणाओं पर आधारित है। यह कोई SEBI-रजिस्टर्ड निवेश सलाह नहीं है।",
    },
    "ta": {
        "pos_sec_title": "நேர்மறை செய்திகள் (Positive News)",
        "neg_sec_title": "எதிர்மறை & கவனிக்க வேண்டிய செய்திகள் (Negative News)",
        "pos_badge": "நேர்மறை",
        "neg_badge": "எதிர்மறை",
        "th_impact": "தாக்கம்",
        "lbl_impact": "செய்தி வகை",
        "jump_pos": "நேர்மறை செய்திகள்",
        "jump_neg": "எதிர்மறை செய்திகள்",
        "name": "Tamil", "btn": "தமிழ்", "in_lang": "ta-IN",
        "font_css": "'Noto Sans Tamil', 'Inter', 'Segoe UI', Roboto, Arial, sans-serif",
        "kicker": "இந்திய பங்குச்சந்தை பிரிவு • அதிகாரப்பூர்வ NSE, BSE, SEBI, RBI & PIB",
        "byline_prefix": "எழுதியவர்:", "updated_lbl": "புதுப்பிப்பு:",
        "highlights_title": "இன்றைய முக்கிய அம்சங்கள்",
        "table_title": "இன்றைய முக்கிய சந்தை செய்திகள் ஒரு பார்வையில்",
        "th_entity": "நிறுவனம் / அமைப்பு", "th_cat": "பிரிவு", "th_headline": "முக்கிய தகவல்", "th_source": "ஆதாரம்",
        "briefs_title": "விரிவான செய்தி சுருக்கம்",
        "lbl_cat": "பிரிவு", "lbl_cap": "சந்தை பிரிவு", "lbl_source": "அதிகாரப்பூர்வ ஆதாரம்", "lbl_time": "நேரம்",
        "lbl_link": "அதிகாரப்பூர்வ அறிவிப்பைப் பார்க்க", "lbl_key_points": "முக்கிய தகவல்கள்:", "sa_impact_default": "முதலீட்டாளர்களுக்கான முக்கிய அம்சங்கள்", "sa_roundup_lbl": "இன்றைய அனைத்து சந்தை செய்திகளையும் படிக்க",
        "faq_title": "இன்றைய சந்தை செய்திகள் குறித்த கேள்விகள் (FAQs)", "q_prefix": "கே:",
        "also_read": "Market Munafa-வில் மேலும் படிக்க",
        "orders_lbl": "கார்ப்பரேட் ஆர்டர் டிராக்கர்",
        "results_lbl": "காலாண்டு முடிவுகள்",
        "live_lbl": "நேரலை சந்தை ஸ்கிரீனர்",
        "disclaimer_lbl": "பொறுப்புத் துறப்பு",
        "disclaimer_txt": "இந்த தினசரி தொகுப்பு அதிகாரப்பூர்வ NSE, BSE, SEBI, RBI மற்றும் PIB அறிவிப்புகளின் அடிப்படையில் தகவல் நோக்கத்திற்காக மட்டுமே. இது முதலீட்டு ஆலோசனை அல்ல.",
    },
    "te": {
        "pos_sec_title": "పాజిటివ్ వార్తలు (Positive News)",
        "neg_sec_title": "నెగటివ్ & జాగ్రత్త వహించాల్సిన వార్తలు (Negative News)",
        "pos_badge": "పాజిటివ్",
        "neg_badge": "నెగటివ్",
        "th_impact": "ప్రభావం",
        "lbl_impact": "వార్త రకం",
        "jump_pos": "పాజిటివ్ వార్తలు",
        "jump_neg": "నెగటివ్ వార్తలు",
        "name": "Telugu", "btn": "తెలుగు", "in_lang": "te-IN",
        "font_css": "'Noto Sans Telugu', 'Inter', 'Segoe UI', Roboto, Arial, sans-serif",
        "kicker": "భారతీయ స్టాక్ మార్కెట్ డెస్క్ • అధికారిక NSE, BSE, SEBI, RBI & PIB",
        "byline_prefix": "బై", "updated_lbl": "అప్‌డేట్:",
        "highlights_title": "నేటి ముఖ్య హైలైట్స్",
        "table_title": "ఒకే చూపులో నేటి ముఖ్య మార్కెట్ వార్తలు",
        "th_entity": "కంపెనీ / సంస్థ", "th_cat": "విభాగం", "th_headline": "ముఖ్య అప్‌డేట్", "th_source": "మూలం",
        "briefs_title": "వివరమైన వార్తలు — సంక్షిప్త సమాచారం",
        "lbl_cat": "విభాగం", "lbl_cap": "మార్కెట్ క్యాప్", "lbl_source": "అధికారిక మూలం", "lbl_time": "సమయం",
        "lbl_link": "అధికారిక ఫైలింగ్ / ప్రకటన చూడండి", "lbl_key_points": "ముఖ్య విశేషాలు:", "sa_impact_default": "ఇన్వెస్టర్లకు దీని ప్రభావం ఏమిటి?", "sa_roundup_lbl": "నేటి అన్ని మార్కెట్ వార్తలను ఒకే చోట చదవండి",
        "faq_title": "నేటి మార్కెట్ వార్తలపై ముఖ్య ప్రశ్నలు (FAQs)", "q_prefix": "ప్ర:",
        "also_read": "Market Munafa లో మరిన్ని వార్తలు",
        "orders_lbl": "కార్పొరేట్ ఆర్డర్ ట్రాకర్",
        "results_lbl": "త్రైమాసిక ఫలితాలు",
        "live_lbl": "లైవ్ మార్కెట్ స్క్రీనర్",
        "disclaimer_lbl": "గమనిక (Disclaimer)",
        "disclaimer_txt": "ఈ రోజువారీ వార్తల సంకలనం అధికారిక NSE, BSE, SEBI, RBI మరియు PIB ప్రకటనల ఆధారంగా కేవలం సమాచారం కోసం మాత్రమే. ఇది పెట్టుబడి సలహా కాదు.",
    },
}

GOOGLE_DISCOVER_HUMAN_MANDATE = """
STRICT 100% HUMAN-WRITTEN + GOOGLE DISCOVER, GOOGLE NEWS & SEARCH RANKING RULES:
1. AUTHENTIC HUMAN JOURNALIST VOICE (ZERO AI / BOT FEEL):
   - Write like a real senior Indian business reporter (Mint / Economic Times / Divya Bhaskar / Gujarat Samachar / Dainik Bhaskar) filing today's market desk update.
   - Start sentence 1 straight with the concrete news (exact company name, ₹ figure, IPO/SEBI/RBI/PIB move). NEVER start with "Today the Indian stock market saw..." or "આજે શેરબજારમાં ઘણા મહત્વના સમાચાર..." or "आज शेयर बाजार में...".
   - Mix short 8-12 word sentences with 16-22 word factual sentences so the rhythm reads naturally like a human writer.
   - Vary openings across cards — NEVER start two consecutive news briefs with the same opening phrase!
2. HUMAN NEWSPAPER HEADLINE, META & FACTUAL ACCURACY RULE (ZERO BOT FEEL!):
   - Write `seo_title` like a real Mint / Economic Times / Divya Bhaskar / Dainik Bhaskar editor using an ACTIVE VERB + CONCRETE NUMBER/EVENT.
   - LISTED COMPANY NAME FIRST: ALWAYS lead with the popular **listed company name** (and popular brand name if widely known, e.g. `OYO (Oravel Stays)`, `HFCL`, `Paytm`) — NEVER lead with an obscure promoter holding company like "MNV Alliances" or "RA Hospitality"!
   - SHORT DATE ONLY: In daily round-up titles, use short date format like `(23 Dec)` — NEVER `(23 Dec 2026)`.
   - STRICT FACTUAL ACCURACY ON FILINGS:
     * NEVER call a SEBI Regulation 31 pledge/encumbrance filing a "stake shift" or "share purchase/sale" — state accurately that it is a pledge/encumbrance disclosure.
     * NEVER invent awkward AI words like "Promoter Buyup" (write "Promoter Open-Market Buy" or "Stake Hike") or filler like "Under SEBI Rules" / "Under SEBI Norms".
   - STRICTLY BANNED robotic title patterns: NEVER write "Topic: A, B & C Updated", ": Market News", "Overhaul", "Inspection Findings", "Key Decisions Taken", "Rules Updated", "Buyup", "Stake Shift", or "Under SEBI Rules".
   - GOOD Standalone Examples:
     * EN: "SEBI Cuts SME IPO Min Bid to ₹1 Lakh and Allows 1-Share Lots"
     * EN: "Tata Motors Clears 1:1 Demerger Plan for Commercial Vehicles Business"
     * GU: "SME IPO માં હવે ₹1 લાખની નવી મર્યાદા અને 1 શેરનો લોટ, SEBI ના મોટા ફેરફારો"
     * HI: "SME IPO में अब ₹1 लाख की न्यूनतम बोली और 1 शेयर का लॉट, SEBI के बड़े फैसले"
   - GOOD Daily Round-Up Examples:
     * EN: "OYO (Oravel Stays) Debt Prepayment, HFCL Promoter Buy & BSE Listings (23 Dec)"
     * GU: "OYO (Oravel Stays) નો દેવું ચૂકવવાનો પ્લાન, HFCL પ્રમોટર ખરીદી અને આજના મુખ્ય અપડેટ્સ (23 Dec)"
     * HI: "OYO (Oravel Stays) का कर्ज भुगतान प्लान, HFCL प्रमोटर खरीदारी और आज के बड़े अपडेट्स (23 Dec)"
   - `meta_description` MUST read like a crisp, human 1-sentence newspaper standfirst with 1-2 exact verified numbers or decisions — NEVER write "SEBI has released a detailed order...", "Read full details...", "In this post...", or vague filler like "comprehensive", "various", "multiple discrepancies".
3. GOOGLE SEARCH & TRENDS INTENT COVERAGE:
   - Weave the verified live investor search keywords provided below naturally into the title, opening lead, and FAQs — ZERO keyword stuffing.
   - Answer the exact practical question an investor asks ("What happened? What is the exact number/date? Which exchange/regulator issued it?").
4. ZERO BANNED AI PHRASES & ZERO SEBI VIOLATIONS:
   - Strictly ban: "delve", "robust", "pivotal", "bolsters", "reinforces", "moreover", "furthermore", "additionally", "notably", "in conclusion", "looking ahead", "in this article", "market observers note", "analysts say", "વધુમાં,", "તદુપરાંત", "નોંધનીય છે કે", "એકંદરે,", "અંતમાં,", "આ લેખમાં", "ચાલો જાણીએ", "इसके अलावा", "गौरतलब है कि", "निष्कर्ष के तौर पर", "कुल मिलाकर".
   - Strictly ZERO buy/sell calls, ZERO target prices, ZERO stop-loss, ZERO stock price predictions.
   - At most 1 em-dash ("—") in the entire JSON output. Keep all digits in English numerals (0-9).
5. ANTI-SLOP CONCRETE EXAMPLES (FOLLOW THIS TONE STRICTLY):
   - BAD (AI robotic): "Market watchdog proceedings culminated in the publication of fresh policy decisions finalized during the board meeting."
   - GOOD (Human journalist): "SEBI cleared new rules on IPO disclosures, mutual fund expense caps, and F&O margins at its December 22 board meeting."
   - BAD (AI Gujarati): "નિયમનકારી સંસ્થા દ્વારા બોર્ડની બેઠકમાં લેવાયેલા મહત્વપૂર્ણ નિર્ણયો પ્રકાશિત કરવામાં આવ્યા છે."
   - GOOD (Human Gujarati): "SEBI ની બોર્ડ મીટિંગમાં IPO ના નિયમો, મ્યુચ્યુઅલ ફંડના ચાર્જ અને F&O માર્જિન અંગે મોટા નિર્ણયો લેવાયા છે."
   - BAD (AI Hindi): "नियामक निकाय द्वारा बोर्ड की बैठक में लिए गए महत्वपूर्ण निर्णय प्रकाशित किए गए हैं."
   - GOOD (Human Hindi): "SEBI की बोर्ड बैठक में IPO नियमों, म्यूचुअल फंड फीस और F&O मार्जिन पर कई अहम बदलाव मंजूर किए गए हैं."
   - NEVER write hollow filler like "the company informed the exchange regarding allotment" or dry copy-pasted legalese like "rolling out a comprehensive review and rationalisation to align with the evolving sector". Start straight with the real-world impact and exact numbers (e.g., "SEBI has halved the minimum SME IPO application size to ₹1 lakh and cut SME trading lots to 1 share...").
6. HUMAN REPORTER STORYTELLING (~90-110 WORDS PER STORY — EXPLAIN THE PDF CLEARLY!):
   - Write EACH news story like a real senior financial reporter explaining an official PDF/exchange filing to an everyday Indian investor (~90 to 110 words per story, split into 2 short, easy-to-read paragraphs separated by a blank line `\n\n`).
   - Paragraph 1 (~45-55 words): Straight news lead — who announced what, exact ₹ figure, dates, ratios, or rule changes from the PDF/filing.
   - Paragraph 2 (~45-55 words): Plain-language human explanation — what does this filing actually mean for the business, shareholders, or common investors? Explain technical terms simply (ZERO buy/sell calls, ZERO target prices, ZERO filler!).
   - NEVER copy-paste raw exchange headers like "Announcement under Regulation 30 (LODR)", "CIN:", "Regd. Office:", "Dear Sir/Madam", "inter-alia", "Schedule III", scrip codes, or Mumbai street addresses!
   - NEVER force clickbait or artificial question headings; use crisp, straight newspaper headings in the target language.
7. FULL-DETAIL NEWSPAPER STYLE & ZERO PDF / EXTERNAL LINKS:
   - Read ALL extracted numbers, tables, ₹ amounts, dates, ratios, and clauses from `raw_summary` and weave EVERY concrete fact cleanly into natural newspaper prose.
   - NEVER insert URLs, `.pdf` links, or tell readers to "download the PDF" / "click official link". Attribute naturally in plain text like a real journalist ("BSE/NSE ફાઈલિંગ મુજબ...", "SEBI ના સત્તાવાર આદેશ મુજબ...").
8. ZERO TECHNICAL FILING JARGON (NO XBRL / NO ROBOTIC TRANSPARENCY FILLER):
   - NEVER mention "XBRL", "XBRL module", "XBRL format", "submitted in XBRL", or hollow filler like "for maintaining transparency under stock market rules" / "પારદર્શિતા જાળવવાના હેતુથી" / "નિયમનકારી અને કાનૂની માર્ગદર્શિકા મુજબ".
   - Always attribute naturally like a real newspaper: "કંપનીએ BSE/NSE ને જણાવ્યું છે કે..." / "कंपनी ने BSE/NSE को बताया कि..." / "In a BSE/NSE filing, the company said...".
""".strip()


# ==============================================================================
# 4. GEMINI RATE LIMITER & CORE HELPERS
# ==============================================================================
class GeminiRateLimiter:
    def __init__(self, max_per_minute=14, max_per_day=499, state_file=".gemini_quota_state.json"):
        self.max_per_minute = max_per_minute
        self.max_per_day = max_per_day
        self.state_file = state_file
        self.minute_timestamps = deque()
        self.state = self._load_state()

    def _today_str(self):
        return datetime.now(IST_TZ).strftime("%Y-%m-%d")

    def _load_state(self):
        today = self._today_str()
        if os.path.exists(self.state_file):
            try:
                with open(self.state_file, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if data.get("date") == today:
                    return {"date": today, "count": int(data.get("count", 0))}
            except Exception:
                pass
        return {"date": today, "count": 0}

    def _save_state(self):
        try:
            with open(self.state_file, "w", encoding="utf-8") as f:
                json.dump(self.state, f)
        except Exception:
            pass

    def remaining_today(self):
        if self.state.get("date") != self._today_str():
            self.state = {"date": self._today_str(), "count": 0}
            self._save_state()
        return max(0, self.max_per_day - int(self.state.get("count", 0)))

    def can_call(self, min_needed=1):
        return self.remaining_today() >= min_needed

    def wait_and_record(self):
        if not self.can_call(1):
            return False
        now = time.monotonic()
        while self.minute_timestamps and (now - self.minute_timestamps[0]) >= 60.0:
            self.minute_timestamps.popleft()
        if len(self.minute_timestamps) >= self.max_per_minute:
            sleep_for = 60.0 - (now - self.minute_timestamps[0]) + 0.3
            if sleep_for > 0:
                print(f"   ⏳ Gemini rate limit ({self.max_per_minute}/min). Sleeping {sleep_for:.1f}s...")
                time.sleep(sleep_for)
        self.minute_timestamps.append(time.monotonic())
        self.state["count"] = int(self.state.get("count", 0)) + 1
        self._save_state()
        return True


class DailyGeminiQuotaExhausted(RuntimeError):
    pass


GEMINI_LIMITER = GeminiRateLimiter(GEMINI_MAX_PER_MINUTE, GEMINI_MAX_PER_DAY, GEMINI_STATE_FILE)


def get_ist_now() -> datetime:
    return datetime.now(IST_TZ)


def strip_html(s: str) -> str:
    return " ".join(re.sub(r"<[^>]+>", " ", html.unescape(str(s or ""))).split())


def clean_short_name(name: str, max_len: int = 30) -> str:
    """Trims company/entity names cleanly on word boundaries (never cuts words mid-way)."""
    s = " ".join(str(name or "").split()).strip()
    if len(s) <= max_len:
        return s
    no_suffix = re.sub(r"\b(?:private\s+limited|pvt\.?\s*ltd\.?|limited|ltd\.?)\b\.?$", "", s, flags=re.I).strip(" ,.-")
    if no_suffix and len(no_suffix) <= max_len:
        return no_suffix
    cand = no_suffix or s
    if len(cand) <= max_len:
        return cand
    cut = cand[:max_len].rsplit(" ", 1)[0].strip(" ,.-")
    return cut if len(cut) >= 4 else cand[:max_len].strip()


def clean_meta_description(text: str, max_len: int = 152, lang_code: str = "en") -> str:
    s = " ".join(str(text or "").split()).strip()
    end_p = "।" if lang_code == "hi" else "."
    if len(s) <= max_len:
        return s + end_p if (s and s[-1] not in ".!?।") else s
    sents = re.split(r"(?<=[.!?।])\s+", s)
    if sents and 90 <= len(sents[0]) <= max_len:
        return sents[0].strip()
    cut = s[:max_len].rsplit(" ", 1)[0].rstrip(" ,;:-–—")
    if lang_code == "en":
        parts = cut.split()
        while parts and re.sub(r"[^a-z]", "", parts[-1].lower()) in DANGLING_META_ENDINGS:
            parts.pop()
        cut = " ".join(parts).rstrip(" ,;:-–—")
    cut = cut or s[:max_len].strip().rstrip(" ,;:-–—")
    return cut + end_p if (cut and cut[-1] not in ".!?।") else cut


def _strip_ai_bot_terms(text: str) -> str:
    s = str(text or "")
    if not STRICT_ZERO_AI_BOT_RE.search(s):
        return s
    for pat, rep in [
        (r"\b(?:ai[\s-]*generated|generated\s+by\s+ai|ai[\s-]*written)\b", "editorial"),
        (r"\b(?:ai[\s-]*powered|ai[\s-]*driven)\b", "tech-enabled"),
        (r"\b(?:auto[\s-]*generated|auto[\s-]*published|automated)\s+(?:report|digest|analysis|update|summary|article|post)\b", "market report"),
        (r"\b(?:auto[\s-]*generated|auto[\s-]*published|automated|automation)\b", "systematic"),
        (r"\b(?:artificial\s+intelligence|machine\s+learning|deep\s+learning|neural\s+network|language\s+model|chatgpt|openai|gemini|claude|llm|gpt|chatbot)\b", "digital software"),
        (r"\b(?:algorithmic|algorithms?|robotic|robots?)\b", "structured"),
        (r"\b(?:scrapers?|scraping|rss\s+feed)\b", "exchange filing"),
        (r"\b(?:bot|bots|ai|a\.i\.)\b", "digital"),
        (r"(?:बॉट\s+द्वारा|एआई\s+द्वारा|ए\.आई\.\s+द्वारा|मशीन\s+द्वारा)", "आधिकारिक डेटा से"),
        (r"(?:ऑटोमेटेड|ऑटो-जेनरेटेड)", "संपादकीय"),
        (r"(?:बॉट|एआई|ए\.आई\.|रोबोटिक|रोबोट|एल्गोरिदम|कृत्रिम\s+बुद्धिमत्ता|चैटजीपीटी|जेमिनी)", "डिजिटल तकनीक"),
    ]:
        s = re.sub(pat, rep, s, flags=re.IGNORECASE)
    return re.sub(r"[ \t]{2,}", " ", s).strip()


KNOWN_UPPER_ACRONYMS = (
    "BHEL", "HAL", "BEL", "NTPC", "ONGC", "RVNL", "IRCTC", "IRFC", "NHPC", "NBCC",
    "HUDCO", "IOCL", "BPCL", "HPCL", "GAIL", "SAIL", "CIL", "PFC", "REC", "SBI",
    "HDFC", "ICICI", "TCS", "HCL", "OPGCL", "PGCIL", "BSNL", "MTNL", "DRDO", "ISRO",
    "SEBI", "RBI", "NSE", "BSE", "NCLT", "USFDA", "EPC", "PSU", "BESS", "HVDC", "GIS",
)
_ACRONYM_FIX_RES = [(re.compile(rf"\b{acr}\b", flags=re.IGNORECASE), acr) for acr in KNOWN_UPPER_ACRONYMS]


def clean_human_text(obj):
    if isinstance(obj, str):
        s = _strip_ai_bot_terms(obj.translate(INDIC_DIGIT_TRANS))
        s = re.sub(r"\*\*([^*]+)\*\*", r"\1", s)
        s = re.sub(r"\b(?:Rs\.?|INR)\s*(?=\d)", "₹", s, flags=re.IGNORECASE)
        s = re.sub(r"₹\s+(?=\d)", "₹", s)
        for _rx, _acr in _ACRONYM_FIX_RES:
            s = _rx.sub(_acr, s)
        if re.search(r"[\u0900-\u097F]", s):
            s = re.sub(r"(\d[\d,\.]*)\s*(?:Cr\.?|crores?)\b", r"\1 करोड़", s, flags=re.IGNORECASE)
            s = re.sub(r"\b(\d+(?:\.\d+)?)\s*months?\b", r"\1 महीने", s, flags=re.IGNORECASE)
            s = re.sub(r"\b(\d+(?:\.\d+)?)\s*years?\b", r"\1 साल", s, flags=re.IGNORECASE)
            s = re.sub(r"\b(\d+(?:\.\d+)?)\s*days?\b", r"\1 दिन", s, flags=re.IGNORECASE)
        if s.count("—") > 1:
            parts = s.split("—")
            s = parts[0] + "—" + " - ".join(parts[1:])
        for pat, rep in AUTO_CLEAN_PATTERNS:
            s = re.sub(pat, rep, s, flags=re.IGNORECASE)
        # Strip broken Indic Unicode halant+vowel glitches (e.g. ્ો / ્ા / ્્)
        s = re.sub(r"\u0ACD+(?=[\u0ABE-\u0ACC])", "", s)
        s = re.sub(r"\u094D+(?=[\u093E-\u094C])", "", s)
        s = re.sub(r"\u0ACD{2,}", "\u0ACD", s)
        s = re.sub(r"\u094D{2,}", "\u094D", s)
        s = re.sub(r"[ \t]{2,}", " ", s)
        s = re.sub(r"[ \t]*\n[ \t]*", "\n", s)
        s = re.sub(r"\n{3,}", "\n\n", s).strip()
        # Capitalize leading ASCII letter if stripping a filler word left a lowercase start
        if s and "a" <= s[0] <= "z":
            s = s[0].upper() + s[1:]
        # Fix lowercase start right after a period + space in English sentences
        s = re.sub(r"(\.\s+)([a-z])", lambda m: m.group(1) + m.group(2).upper(), s)
        return s
    if isinstance(obj, list):
        return [clean_human_text(x) for x in obj]
    if isinstance(obj, dict):
        return {k: clean_human_text(v) for k, v in obj.items()}
    return obj


def get_daily_slug(now_ist=None) -> str:
    """Fixed ONCE-PER-DAY focus slug: today-share-news-DD-MM-YYYY (e.g. today-share-news-30-12-2026)."""
    dt = now_ist or get_ist_now()
    return f"today-share-news-{dt.strftime('%d-%m-%Y')}"


def get_daily_slug_for_lang(lang_code: str, now_ist=None) -> str:
    """LOCKED permanent daily digest slug per language — generated ONCE per day, NEVER changes!"""
    dt = now_ist or get_ist_now()
    return f"today-share-news-{dt.strftime('%d-%m-%Y')}"


DAILY_SLUG_FILLER_WORDS = {
    "the", "a", "an", "of", "for", "to", "in", "on", "at", "by", "from", "with", "into", "over",
    "and", "or", "its", "their", "this", "that", "has", "have", "are", "was", "were", "will",
    "ltd", "limited", "private", "pvt", "india", "company", "reg", "regulation", "intimation",
    "disclosure", "under", "bse", "nse", "held", "dated", "date", "today", "todays", "latest",
    "key", "major", "big", "fresh", "new", "update", "updates", "news", "market", "stock",
    "stocks", "share", "shares", "roundup", "daily", "highlights", "brief", "report",
    "jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec",
    "2025", "2026", "2027", "2028", "rs", "inr",
}


def _slugify_entity(name: str, max_words: int = 2) -> str:
    low = str(name or "").strip().lower()
    if low == "sebi":
        return "sebi"
    if "reserve bank" in low or low == "rbi":
        return "rbi"
    if "govt of india" in low or "pib" in low:
        return "india-govt"
    if "bse" in low and "exchange" in low:
        return "bse"
    if "nse" in low and "exchange" in low:
        return "nse"
    s = re.sub(r"\b(?:private\s+limited|pvt\.?\s*ltd\.?|limited|ltd\.?|india)\b", " ", low)
    toks = [w for w in re.sub(r"[^a-z0-9]+", " ", s).split() if len(w) >= 2]
    return "-".join(toks[:max_words]).strip("-")


def _extract_catalyst_slug_tag(item: dict) -> str:
    blob = f"{item.get('category', '')} {item.get('raw_title', '')} {str(item.get('raw_summary', ''))[:400]}".lower()
    checks = [
        (r"\bsme\s+ipo\b", "sme-ipo-rules"),
        (r"\bboard\s+meeting\b.*\bsebi\b|\bsebi\b.*\bboard\s+meeting\b", "board-decisions"),
        (r"\bdemerger\b", "demerger"),
        (r"\bmerger|amalgamation\b", "merger"),
        (r"\bbonus\s+issue|\bbonus\b", "bonus-issue"),
        (r"\bstock\s+split|sub-?division\b", "stock-split"),
        (r"\bbuyback\b", "buyback"),
        (r"\busfda\b", "usfda-update"),
        (r"\bopen\s+offer\b", "open-offer"),
        (r"\bdelisting\b", "delisting"),
        (r"\bacquisition|acquire|takeover\b", "acquisition"),
        (r"\bjoint\s+venture\b", "joint-venture"),
        (r"\bipo|drhp|rhp|new\s+listing|listing\s+of\b", "ipo-listing"),
        (r"\bdividend\b", "dividend"),
        (r"\bqip|rights\s+issue|preferential\s+issue|fund\s+rais\b", "fund-raise"),
        (r"\brepo\s+rate|mpc|monetary\s+policy\b", "policy-update"),
        (r"\btrade\s+(?:deal|agreement|pact)|\bfta\b", "trade-deal"),
        (r"\bnifty|sensex|msci|reclassification|amfi\b", "index-rejig"),
        (r"\bresult\s+date\b|board\s+meeting\s+(?:intimation|scheduled|to\s+be\s+held)", "result-date"),
        (r"\bpenalty|gst\s+demand|tax\s+demand|sebi\s+order\b", "regulatory-order"),
        (r"\bcircular|guidelines|framework|rules\b", "new-rules"),
    ]
    for pat, tag in checks:
        if re.search(pat, blob, flags=re.I):
            return tag
    return "news"


def rank_best_news_for_seo(items: list[dict]) -> tuple[dict | None, list[dict]]:
    """
    Ranks today's news items strictly by investor impact so the BEST story always drives
    the dynamic URL slug, headline (#1 position), and thumbnail!
    """
    valid = [it for it in (items or []) if isinstance(it, dict) and it.get("entity")]
    if not valid:
        return None, []

    def _eff_score(it: dict) -> tuple[float, float, float]:
        prio = float(it.get("priority") or 0)
        if prio <= 100:
            src_low = str(it.get("source") or "").lower()
            sc = "macro" if "pib" in src_low else ("reg" if any(k in src_low for k in ("sebi", "rbi", "notices", "circulars", "sensex")) else "stock")
            prio = float(score_news_importance(
                sc,
                str(it.get("category") or ""),
                str(it.get("cap_label") or ""),
                float(it.get("market_cap_cr") or 0),
                f"{it.get('raw_title', '')} {str(it.get('raw_summary', ''))[:600]}",
            ))
        return (prio, float(it.get("market_cap_cr") or 0), float(it.get("event_ts") or 0))

    ranked = sorted(valid, key=_eff_score, reverse=True)
    return ranked[0], ranked


def build_dynamic_daily_news_slug(items: list[dict], now_ist=None, en_draft: dict = None) -> str:
    """
    Builds a crisp, human SEO URL slug tailored to today's BEST / BIGGEST news story!
    Automatically updates whenever a bigger/higher-impact story arrives during the day.
    Examples:
      - SEBI SME IPO rules + Tata Steel Merger -> `sebi-sme-ipo-1-lakh-tata-steel-merger-24-dec-2026`
      - Tata Steel NCLT Merger (top story)     -> `tata-steel-ninl-merger-nclt-approval-24-dec-2026`
      - Mankind Pharma Q3 Result Date          -> `mankind-pharma-result-date-24-dec-2026`
    """
    dt = now_ist or get_ist_now()
    date_part = dt.strftime("%d-%b-%Y").lower()
    lead, ranked = rank_best_news_for_seo(items)
    if not lead:
        return get_daily_slug(dt)

    lead_slug = _slugify_entity(lead.get("entity", ""), max_words=2)
    if not lead_slug:
        return get_daily_slug(dt)
    lead_first_tok = lead_slug.split("-")[0]

    # 1. Prefer Gemini English `url_slug` (if clean & anchored to today's #1 lead entity!)
    if isinstance(en_draft, dict):
        ai_slug = str(en_draft.get("url_slug") or "").strip().lower()
        if ai_slug:
            cleaned_ai = re.sub(r"(?<=\d),(?=\d)", "", ai_slug).replace(date_part, " ")
            raw_toks = re.sub(r"[^a-z0-9\s-]", " ", cleaned_ai).replace("-", " ").split()
            kept, seen = [], set()
            for w in raw_toks:
                if not w or w in seen or w in DAILY_SLUG_FILLER_WORDS:
                    continue
                if re.fullmatch(r"20\d{2}", w) or re.fullmatch(r"\d{1,2}(?:st|nd|rd|th)", w):
                    continue
                if len(w) < 2 and not w.isdigit():
                    continue
                if w.isdigit() and len(w) > 4:
                    continue
                next_cand = f"{'-'.join(kept + [w])}-{date_part}"
                if len(next_cand) > 68:
                    break
                seen.add(w)
                kept.append(w)
                if len(kept) >= 8:
                    break
            if len(kept) >= 2 and lead_first_tok in kept[:3]:
                cand = f"{'-'.join(kept)}-{date_part}"
                cand = re.sub(r"-{2,}", "-", cand).strip("-")
                if len(cand) <= 68:
                    return cand

    # 2. Deterministic clean slug built straight from #1 best story (+ #2 if different entity)
    cat_tag = _extract_catalyst_slug_tag(lead)
    parts = [lead_slug]
    for t in cat_tag.split("-"):
        if t and t not in parts[0].split("-"):
            parts.append(t)

    if len(ranked) >= 2:
        sec_slug = _slugify_entity(ranked[1].get("entity", ""), max_words=2)
        if sec_slug and sec_slug != lead_slug and sec_slug.split("-")[0] != lead_first_tok:
            cand_with_2 = f"{'-'.join(parts)}-{sec_slug}-{date_part}"
            cand_with_2 = re.sub(r"-{2,}", "-", cand_with_2).strip("-")
            if len(cand_with_2) <= 66:
                return cand_with_2

    cand = f"{'-'.join(parts)}-{date_part}"
    cand = re.sub(r"-{2,}", "-", cand).strip("-")
    return cand[:68].rstrip("-")


def normalize_link_key(url: str) -> str:
    """Builds a stable, date-independent key from official filing URL or attachment filename."""
    s = str(url or "").strip()
    if not s:
        return ""
    try:
        parsed = urllib.parse.urlparse(s)
        path = parsed.path.strip().lower()
        fname = path.rsplit("/", 1)[-1]
        if fname.endswith((".pdf", ".xml", ".xbrl", ".zip")) and len(fname) >= 8:
            return f"file:{fname}"
        host = parsed.netloc.lower().replace("www.", "")
        qs = urllib.parse.parse_qs(parsed.query)
        keep_q = "&".join(
            f"{k}={qs[k][0]}"
            for k in sorted(qs)
            if k.lower() in ("prid", "id", "newsid", "relid", "docid", "file", "guid") and qs[k]
        )
        return f"{host}{path}" + (f"?{keep_q}" if keep_q else "")
    except Exception:
        return s.lower()[:160]


def make_title_fingerprint(title: str) -> str:
    """Stable date-independent fingerprint of a news headline so old news never repeats on a new date."""
    s = strip_html(title).lower()
    s = re.sub(r"\b\d{1,2}[-/\s](?:jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*[-/\s]\d{2,4}\b", " ", s)
    s = re.sub(r"\b\d{1,2}[-/]\d{1,2}[-/]\d{2,4}\b", " ", s)
    s = re.sub(r"\b20\d{2}[-/]\d{2}[-/]\d{2}\b", " ", s)
    return re.sub(r"[^a-z0-9]", "", s)[:72]


def make_permanent_item_uid(title: str, link: str = "") -> tuple[str, str, str]:
    """Computes a PERMANENT (date-independent) item_uid, link_key, and title_fp."""
    link_key = normalize_link_key(link)
    title_fp = make_title_fingerprint(title)
    basis = link_key if link_key else title_fp
    uid = hashlib.md5(f"{basis}|{title_fp[:48]}".encode("utf-8")).hexdigest()
    return uid, link_key, title_fp


def has_older_date_in_url(url: str, today_date) -> bool:
    """Detects NSE/BSE corporate filing URLs that explicitly carry a past filing date (e.g. _17122026113553_ or _20261217_)."""
    s = str(url or "")
    if not s:
        return False
    # Pattern 1: NSE _DDMMYYYYHHMMSS_ (e.g. OMPOWER_17122026113553_...)
    m_nse = re.search(r"_(0[1-9]|[12]\d|3[01])(0[1-9]|1[0-2])(202\d)\d{6}_", s)
    if m_nse:
        try:
            f_dt = datetime(int(m_nse.group(3)), int(m_nse.group(2)), int(m_nse.group(1))).date()
            if f_dt < today_date and (today_date - f_dt).days <= 365:
                return True
        except Exception:
            pass
    # Pattern 2: _YYYYMMDD_ (e.g. REG30_PARA_B_22605_WebXMLFile_20261217_142124207.xml)
    m_ymd = re.search(r"_(202\d)(0[1-9]|1[0-2])(0[1-9]|[12]\d|3[01])(?:_|\.)", s)
    if m_ymd:
        try:
            f_dt = datetime(int(m_ymd.group(1)), int(m_ymd.group(2)), int(m_ymd.group(3))).date()
            if f_dt < today_date and (today_date - f_dt).days <= 365:
                return True
        except Exception:
            pass
    return False


def init_seen_db():
    conn = sqlite3.connect(SEEN_DB_FILE)
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS seen_items (
            item_uid TEXT PRIMARY KEY,
            link_key TEXT DEFAULT '',
            title_fp TEXT DEFAULT '',
            day_key TEXT,
            title TEXT,
            created_at TEXT
        )
        """
    )
    # Safe migration for existing SQLite databases created before this update
    for col in ("link_key", "title_fp"):
        try:
            conn.execute(f"ALTER TABLE seen_items ADD COLUMN {col} TEXT DEFAULT ''")
        except sqlite3.OperationalError:
            pass
    conn.execute("CREATE INDEX IF NOT EXISTS idx_seen_link_key ON seen_items (link_key)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_seen_title_fp ON seen_items (title_fp)")
    # Backfill title_fp for any legacy rows so older-date titles are permanently blocked
    legacy_rows = conn.execute(
        "SELECT item_uid, title FROM seen_items WHERE (title_fp IS NULL OR title_fp = '') AND title IS NOT NULL AND title != ''"
    ).fetchall()
    if legacy_rows:
        for old_uid, old_title in legacy_rows:
            conn.execute(
                "UPDATE seen_items SET title_fp = ? WHERE item_uid = ?",
                (make_title_fingerprint(old_title), old_uid),
            )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS standalone_posts (
            item_uid TEXT PRIMARY KEY,
            link_key TEXT DEFAULT '',
            title_fp TEXT DEFAULT '',
            day_key TEXT,
            slug TEXT,
            entity TEXT,
            created_at TEXT,
            layout_ver INTEGER DEFAULT 1
        )
        """
    )
    try:
        conn.execute("ALTER TABLE standalone_posts ADD COLUMN layout_ver INTEGER DEFAULT 1")
    except sqlite3.OperationalError:
        pass
    conn.execute("CREATE INDEX IF NOT EXISTS idx_sa_link_key ON standalone_posts (link_key)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_sa_title_fp ON standalone_posts (title_fp)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_sa_day_key ON standalone_posts (day_key)")
    conn.commit()
    return conn


def _is_priority_regulatory(obj: dict) -> bool:
    """True for high-priority official regulator/policy feeds (SEBI, RBI, PIB) that must NEVER be evicted."""
    if not isinstance(obj, dict):
        return False
    src_txt = f"{obj.get('feed_name', '')} {obj.get('source', '')} {obj.get('entity', '')}".lower()
    return any(k in src_txt for k in ("sebi", "rbi", "reserve bank", "pib"))


def is_item_seen(conn, item_uid: str, link_key: str = "", title_fp: str = "") -> bool:
    """Checks across ALL previous dates so an older date's news can NEVER reappear on a new date."""
    cur = conn.execute(
        """
        SELECT 1 FROM seen_items
        WHERE item_uid = ?
           OR (? != '' AND link_key = ?)
           OR (? != '' AND title_fp = ?)
        LIMIT 1
        """,
        (item_uid, link_key, link_key, title_fp, title_fp),
    )
    return cur.fetchone() is not None


def is_item_seen_on_older_date(conn, item_uid: str, today_str: str, link_key: str = "", title_fp: str = "") -> bool:
    """
    Returns True ONLY if this item was recorded on a PREVIOUS date (day_key != today_str).
    Allows recovering today's SEBI/RBI/PIB items if an earlier run dropped or evicted them,
    while still strictly blocking yesterday's or older news forever.
    """
    cur = conn.execute(
        """
        SELECT day_key FROM seen_items
        WHERE item_uid = ?
           OR (? != '' AND link_key = ?)
           OR (? != '' AND title_fp = ?)
        LIMIT 1
        """,
        (item_uid, link_key, link_key, title_fp, title_fp),
    )
    row = cur.fetchone()
    if row is None:
        return False
    return str(row[0] or "") != str(today_str or "")


def mark_item_seen(conn, item_uid: str, day_key: str, title: str, link_key: str = "", title_fp: str = ""):
    if not title_fp:
        title_fp = make_title_fingerprint(title)
    conn.execute(
        """
        INSERT OR IGNORE INTO seen_items (item_uid, link_key, title_fp, day_key, title, created_at)
        VALUES (?, ?, ?, ?, ?, ?)
        """,
        (item_uid, link_key or "", title_fp, day_key, title[:180], get_ist_now().isoformat(timespec="seconds")),
    )
    conn.commit()


def get_standalone_record(conn, item_uid: str, link_key: str = "", title_fp: str = ""):
    cur = conn.execute(
        """
        SELECT day_key, slug, COALESCE(layout_ver, 1) FROM standalone_posts
        WHERE item_uid = ?
           OR (? != '' AND link_key = ?)
           OR (? != '' AND title_fp = ?)
        LIMIT 1
        """,
        (item_uid, link_key, link_key, title_fp, title_fp),
    )
    return cur.fetchone()


def is_standalone_published(conn, item_uid: str, link_key: str = "", title_fp: str = "", today_str: str = "") -> bool:
    row = get_standalone_record(conn, item_uid, link_key=link_key, title_fp=title_fp)
    if row is None:
        return False
    rec_day, _, rec_ver = str(row[0] or ""), str(row[1] or ""), int(row[2] or 1)
    # Allow a 1-time clean refresh ONLY for today's post if it was published with an older layout/PDF version
    if today_str and rec_day == today_str and (rec_ver < STANDALONE_LAYOUT_VERSION or FORCE_REFRESH):
        return False
    return True


def count_standalone_today(conn, today_str: str) -> int:
    cur = conn.execute(
        "SELECT COUNT(*) FROM standalone_posts WHERE day_key = ? AND COALESCE(layout_ver, 1) >= ?",
        (today_str, STANDALONE_LAYOUT_VERSION),
    )
    row = cur.fetchone()
    return int(row[0] or 0) if row else 0


def mark_standalone_published(conn, item_uid: str, day_key: str, slug: str, entity: str, link_key: str = "", title_fp: str = ""):
    conn.execute(
        """
        INSERT INTO standalone_posts (item_uid, link_key, title_fp, day_key, slug, entity, created_at, layout_ver)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?)
        ON CONFLICT(item_uid) DO UPDATE SET
            slug = excluded.slug,
            layout_ver = excluded.layout_ver,
            created_at = excluded.created_at
        """,
        (item_uid, link_key or "", title_fp or "", day_key, slug[:140], entity[:80], get_ist_now().isoformat(timespec="seconds"), STANDALONE_LAYOUT_VERSION),
    )
    conn.commit()


def load_daily_state(conn=None) -> dict:
    now_ist = get_ist_now()
    today_str = now_ist.strftime("%Y-%m-%d")
    slug = get_daily_slug(now_ist)
    state = {
        "date": today_str,
        "slug": slug,
        "prev_slugs": [],
        "items": [],
        "published_langs": [],
        "last_published_count": 0,
        "thumb_url": "",
    }
    if os.path.exists(DAILY_STATE_FILE):
        try:
            with open(DAILY_STATE_FILE, "r", encoding="utf-8") as f:
                saved = json.load(f)
            if isinstance(saved, dict):
                if saved.get("date") == today_str:
                    state.update(saved)
                elif conn is not None and isinstance(saved.get("items"), list):
                    # New date started: permanently archive all previous-date items into SQLite so they never repeat
                    prev_day = str(saved.get("date") or "prev")
                    archived = 0
                    for prev_it in saved["items"]:
                        if not isinstance(prev_it, dict):
                            continue
                        p_title = str(prev_it.get("raw_title") or prev_it.get("entity") or "").strip()
                        p_link = str(prev_it.get("link") or "").strip()
                        if p_title or p_link:
                            p_uid, p_lk, p_tfp = make_permanent_item_uid(p_title, p_link)
                            mark_item_seen(conn, p_uid, prev_day, p_title, link_key=p_lk, title_fp=p_tfp)
                            archived += 1
                    if archived:
                        print(f"🔒 Archived {archived} previous-date ({prev_day}) news items into SQLite — blocked from appearing today.")
        except Exception as exc:
            print(f"ℹ️ Daily state read warning: {exc}")
    cleaned_state_items = []
    seen_ent_state = set()
    for it in state["items"]:
        if not isinstance(it, dict) or not it.get("entity"):
            continue
        blob_s = f"{it.get('category', '')} {it.get('raw_title', '')} {str(it.get('raw_summary', ''))[:600]}"
        src_s = str(it.get("source") or "").lower()
        # Purge any previously cached Order Wins, Actual Declared Results, XBRL, or duplicate company entries
        # (Keep upcoming Result Date / Board Meeting notifications!)
        if not _is_priority_regulatory(it):
            mcap_s = float(it.get("market_cap_cr") or 0)
            if (
                is_excluded_order_or_declared_result(blob_s, feed_name=src_s)
                or STOCK_ROUTINE_NOISE_RE.search(blob_s)
                or is_minor_tax_or_penalty_noise(blob_s)
                or it.get("category") == "Order / Contract"
                or (it.get("category") == "Quarterly Results" and not is_result_date_intimation(blob_s, feed_name=src_s))
                or (mcap_s > 0 and mcap_s < MIN_MARKET_CAP_CR and it.get("category") != "IPO & New Listing")
                or (is_result_date_intimation(blob_s, feed_name=src_s) and mcap_s > 0 and mcap_s < RESULT_DATE_MIN_MCAP_CR)
            ):
                continue
            if it.get("category") == "Quarterly Results" and is_result_date_intimation(blob_s, feed_name=src_s):
                it["category"] = "Result Date / Board Meeting"
        it["entity"] = clean_short_name(it["entity"], max_len=30)
        ent_norm = re.sub(r"[^a-z0-9]+", "", it["entity"].lower())
        if not _is_priority_regulatory(it) and ent_norm:
            if ent_norm in seen_ent_state:
                continue
            seen_ent_state.add(ent_norm)
        if it.get("sentiment") not in ("positive", "negative"):
            it["sentiment"] = detect_news_sentiment(
                it.get("category", ""),
                f"{it.get('raw_title', '')} {it.get('raw_summary', '')}",
            )
        cleaned_state_items.append(it)
    state["items"] = cleaned_state_items
    # LOCK today's daily digest slug permanently (today-share-news-DD-MM-YYYY) — NEVER changes mid-day!
    state["slug"] = slug
    state["hi_slug"] = get_daily_slug_for_lang("hi", now_ist)
    return state


def save_daily_state(state: dict):
    try:
        with open(DAILY_STATE_FILE, "w", encoding="utf-8") as f:
            json.dump(state, f, ensure_ascii=False, indent=2)
    except Exception as exc:
        print(f"⚠️ Daily state save warning: {exc}")


# ==============================================================================
# 5. GOOGLE TRENDS INDIA & LIVE SEARCH INTENT FETCHER (FOR DISCOVER / SEO)
# ==============================================================================
def fetch_live_trending_keywords(items: list[dict]) -> list[str]:
    """Pulls live SEBI-safe Indian market search queries matching today's top entities."""
    top_entities = []
    for it in items[:5]:
        ent = re.sub(r"\b(limited|ltd|india|govt of india|pib|exchange)\b", "", str(it.get("entity") or ""), flags=re.I)
        ent = " ".join(ent.split()).strip()
        if len(ent) >= 3 and ent not in top_entities:
            top_entities.append(ent)

    unsafe_terms = ("target", "buy", "sell", "prediction", "multibagger", "forecast", "tips", "tomorrow", "upper circuit", "jackpot")
    found, seen = [], set()

    def _add(q):
        qc = " ".join(str(q or "").split()).strip()
        low = qc.lower()
        if not qc or len(qc) < 5 or len(qc) > 58 or low in seen:
            return
        if any(u in low for u in unsafe_terms):
            return
        seen.add(low)
        found.append(qc)

    try:
        r = requests.get("https://trends.google.com/trending/rss?geo=IN", headers=HEADERS, timeout=6)
        if r.status_code == 200 and r.content:
            root = ET.fromstring(r.content)
            for node in root.findall(".//item")[:25]:
                t_el = node.find("title")
                if t_el is not None and t_el.text:
                    txt = t_el.text.strip()
                    if any(ent.lower() in txt.lower() for ent in top_entities):
                        _add(txt)
    except Exception:
        pass

    for ent in top_entities[:3]:
        try:
            url = f"https://suggestqueries.google.com/complete/search?client=firefox&gl=in&hl=en&q={urllib.parse.quote(ent + ' share news')}"
            resp = requests.get(url, headers=HEADERS, timeout=5)
            if resp.status_code == 200:
                payload = resp.json()
                for s in (payload[1] if isinstance(payload, list) and len(payload) > 1 else [])[:2]:
                    _add(s)
        except Exception:
            continue

    if not any("today share news" in x.lower() for x in found):
        found.insert(0, "today share news")
    if len(found) < 3:
        found.extend([f"{ent} news today" for ent in top_entities[:2]] + ["Indian stock market news today", "NSE BSE updates today"])
    return found[:6]


# ==============================================================================
# 6. BUILT-IN XML/RSS PARSER & DATE PARSER (ZERO EXTERNAL PARSER DEPS)
# ==============================================================================
def parse_rss_datetime(pub_raw: str):
    raw = re.sub(r"\bIST\b", "+0530", str(pub_raw or "").strip())
    if not raw:
        return None
    try:
        dt = parsedate_to_datetime(raw)
        if dt is not None:
            return dt.replace(tzinfo=IST_TZ) if dt.tzinfo is None else dt.astimezone(IST_TZ)
    except Exception:
        pass
    try:
        dt = datetime.fromisoformat(raw.replace("Z", "+00:00"))
        return dt.replace(tzinfo=IST_TZ) if dt.tzinfo is None else dt.astimezone(IST_TZ)
    except Exception:
        pass
    cleaned = re.sub(r"\s*[+-]\d{4}$", "", raw).strip()
    for fmt in (
        "%d-%b-%Y %H:%M:%S", "%d-%B-%Y %H:%M:%S", "%d-%m-%Y %H:%M:%S",
        "%d/%m/%Y %H:%M:%S", "%Y-%m-%d %H:%M:%S", "%Y-%m-%dT%H:%M:%S",
        "%d-%b-%Y", "%d/%m/%Y", "%d %b %Y", "%d %b, %Y", "%d %B %Y", "%d %B, %Y",
        "%b %d, %Y", "%B %d, %Y", "%Y-%m-%d",
    ):
        try:
            return datetime.strptime(cleaned, fmt).replace(tzinfo=IST_TZ)
        except Exception:
            continue
    return None


def _xml_child_text(node, names: set[str]) -> str:
    for ch in list(node):
        tag_local = ch.tag.rsplit("}", 1)[-1].lower()
        if tag_local in names and ch.text:
            return ch.text.strip()
    return ""


def _extract_html_tables_structured(raw_html: str) -> list[str]:
    rows_out = []
    for tbl_m in re.findall(r"<table\b[^>]*>(.*?)</table>", str(raw_html or ""), flags=re.I | re.S):
        for tr_m in re.findall(r"<tr\b[^>]*>(.*?)</tr>", tbl_m, flags=re.I | re.S):
            cells = [" ".join(html.unescape(re.sub(r"<[^>]+>", " ", c)).split()).strip()
                     for c in re.findall(r"<t[hd]\b[^>]*>(.*?)</t[hd]>", tr_m, flags=re.I | re.S)]
            cells = [c for c in cells if c]
            if len(cells) >= 2:
                rows_out.append(" | ".join(cells[:7]))
    return rows_out


def _extract_pdf_text_bytes(pdf_bytes: bytes, max_chars: int = 18000, max_pages: int = 24, section_aware: bool = True) -> str:
    """
    HIGH-CLARITY TABLE-AWARE PDF READER:
      1) Uses pdfplumber (if installed) to extract BOTH structured Annexure/SEBI tables (`Col1 | Col2`)
         and clean page text across front & final pages.
      2) Falls back seamlessly to pypdf.
      3) Uses section-aware proportional extraction for long SEBI/RBI Board releases.
    """
    if not pdf_bytes:
        return ""
    try:
        cleaned_pages = []
        try:
            import pdfplumber
            with pdfplumber.open(io.BytesIO(pdf_bytes)) as pdf:
                total_pdf_pages = len(pdf.pages)
                if total_pdf_pages > max_pages and max_pages >= 6:
                    chosen_indices = list(range(max_pages - 3)) + list(range(total_pdf_pages - 3, total_pdf_pages))
                else:
                    chosen_indices = list(range(min(total_pdf_pages, max_pages)))
                for pg_i in chosen_indices:
                    page = pdf.pages[pg_i]
                    txt = (page.extract_text(layout=False) or "").strip()
                    tbl_lines = []
                    try:
                        for tbl in (page.extract_tables() or []):
                            for row in (tbl or []):
                                cells = [" ".join(str(c or "").split()).strip() for c in row]
                                cells = [c for c in cells if c]
                                if len(cells) >= 2:
                                    tbl_lines.append(" | ".join(cells[:7]))
                    except Exception:
                        pass
                    pg_combined = txt
                    if tbl_lines:
                        pg_combined = (pg_combined + "\n[TABLE DATA] " + " ; ".join(tbl_lines[:24])).strip()
                    if pg_combined:
                        pg_combined = re.sub(r"\bPage\s+\d+\s+of\s+\d+\b", " ", pg_combined, flags=re.I)
                        cleaned_pages.append(pg_combined.strip())
        except Exception:
            cleaned_pages = []

        if not cleaned_pages:
            from pypdf import PdfReader
            reader = PdfReader(io.BytesIO(pdf_bytes))
            total_pdf_pages = len(reader.pages)
            if total_pdf_pages > max_pages and max_pages >= 6:
                chosen_indices = list(range(max_pages - 3)) + list(range(total_pdf_pages - 3, total_pdf_pages))
            else:
                chosen_indices = list(range(min(total_pdf_pages, max_pages)))
            for pg_i in chosen_indices:
                txt = (reader.pages[pg_i].extract_text() or "").strip()
                if not txt:
                    continue
                txt = re.sub(r"\bPage\s+\d+\s+of\s+\d+\b", " ", txt, flags=re.I)
                cleaned_pages.append(txt.strip())
        if not cleaned_pages:
            return ""

        joined = "\n".join(cleaned_pages)
        joined = re.sub(r"Communications Division,?\s*SEBI Bhavan[^\n]*\n?", " ", joined, flags=re.I)
        joined = re.sub(r"Tel:\s*\+91[^\n]*\n?", " ", joined, flags=re.I)
        joined = re.sub(r"\bCIN\s*[:\-]?\s*[A-Z0-9]{15,25}\b", " ", joined, flags=re.I)
        joined = re.sub(r"(?:Regd\.?|Registered|Corporate)\s+Office\s*[:\-][^\n]{0,220}", " ", joined, flags=re.I)
        joined = re.sub(r"\b(?:Phone|Tel|Email|Website|Fax)\s*[:\-][^\n|]{0,90}", " ", joined, flags=re.I)
        joined = re.sub(r"(?:Dear\s+Sir\s*/?\s*Madam|Listing\s+Department\s+BSE\s+Limited|Phiroze\s+Jeejeebhoy\s+Towers|Dalal\s+Street|National\s+Stock\s+Exchange\s+of\s+India\s+Limited|Exchange\s+Plaza|Bandra[- ]Kurla\s+Complex)[^\n]{0,140}", " ", joined, flags=re.I)
        compact_all = re.sub(r"\s+", " ", joined).strip()
        if len(compact_all) <= max_chars or not section_aware:
            return compact_all[:max_chars]

        # Section-aware split for lettered board/policy agendas ("A. ...", "B. ...", ..., "H. ...")
        sec_splits = re.split(r"(?=(?:^|\n)\s*[A-Z]\.\s+)", joined)
        sec_splits = [s.strip() for s in sec_splits if len(s.strip()) > 40]
        if len(sec_splits) >= 3:
            header_part = re.sub(r"\s+", " ", sec_splits[0]).strip()[:500]
            body_secs = sec_splits[1:]
            total_body_len = sum(len(re.sub(r"\s+", " ", s)) for s in body_secs)
            avail = max_chars - len(header_part) - (len(body_secs) * 6)
            out_parts = [header_part]
            for sec in body_secs:
                sec_clean = re.sub(r"\s+", " ", sec).strip()
                budget = max(900, int(avail * (len(sec_clean) / max(total_body_len, 1))))
                if len(sec_clean) <= budget:
                    out_parts.append(sec_clean)
                else:
                    sents = re.split(r"(?<=[.?!])\s+", sec_clean)
                    kept, used_len = [], 0
                    for idx_s, sent in enumerate(sents):
                        if idx_s >= 2 and re.search(
                            r"\b(consultation\s+paper|public\s+comments|working\s+group|advisory\s+committee|expected\s+to\s+facilitate|keep\s+pace\s+with)\b",
                            sent,
                            flags=re.I,
                        ):
                            continue
                        if used_len + len(sent) + 1 <= budget:
                            kept.append(sent)
                            used_len += len(sent) + 1
                    if not kept:
                        kept = [sec_clean[:budget].rsplit(" ", 1)[0]]
                    out_parts.append(" ".join(kept))
            return " | ".join(out_parts)[:max_chars]

        # Balanced page slicing fallback if no lettered sections exist
        per_pg = max(450, max_chars // max(len(cleaned_pages), 1))
        out_parts = [re.sub(r"\s+", " ", p).strip()[:per_pg] for p in cleaned_pages if p.strip()]
        return " ".join(out_parts)[:max_chars]
    except Exception:
        return ""


def _ocr_scanned_pdf_with_gemini(pdf_bytes: bytes) -> str:
    """Fallback OCR via Gemini when an official BSE/NSE/SEBI PDF is scanned (image-only)."""
    if not pdf_bytes or len(pdf_bytes) > 6 * 1024 * 1024 or not GEMINI_LIMITER.wait_and_record():
        return ""
    for key in get_gemini_keys():
        try:
            client = genai.Client(api_key=key)
            resp = client.models.generate_content(
                model=ACTIVE_MODEL,
                contents=[
                    types.Part.from_bytes(data=pdf_bytes, mime_type="application/pdf"),
                    "Extract ALL exact text, tables, ₹/USD/EUR figures (with exact units like Crore/Lakh/Million), percentages, ratios, dates, and company/regulator names accurately. Do not summarize or guess.",
                ],
                config=types.GenerateContentConfig(temperature=0.05),
            )
            txt = (resp.text or "").strip()
            if len(txt) > 100:
                return txt[:16000]
        except Exception:
            continue
    return ""


def _extract_xbrl_xml_bytes(xml_bytes: bytes, max_chars: int = 18000) -> str:
    """
    DEEP XBRL / XML READER:
      - Parses XBRL unitRef & scale attributes accurately (Lakhs vs Crores vs raw INR).
      - Decodes embedded HTML tables inside XBRL TextBlocks into crisp `Key | Value` rows.
      - Auto-annotates raw INR values >= 1 Crore (`= ₹X.XX Cr`).
    """
    ignore = {"identifier", "scheme", "instant", "startdate", "enddate", "measure", "explicitmember", "typedmember", "context", "unit", "schemaref"}
    lines = []
    try:
        root = ET.fromstring(xml_bytes)
        unit_map = {}
        for u_el in root.iter():
            if u_el.tag.split("}")[-1].lower() == "unit":
                uid = u_el.attrib.get("id", "")
                m_txt = " ".join((ch.text or "").strip() for ch in u_el.iter() if ch.tag.split("}")[-1].lower() == "measure").strip()
                if uid and m_txt:
                    unit_map[uid] = m_txt

        for elem in root.iter():
            val = (elem.text or "").strip()
            tag_local = elem.tag.split("}")[-1].strip()
            if not val or tag_local.lower() in ignore:
                continue
            raw_unesc = html.unescape(val)
            label = re.sub(r"(?<!^)(?=[A-Z])", " ", tag_local)
            if "<table" in raw_unesc.lower():
                t_rows = _extract_html_tables_structured(raw_unesc)
                if t_rows:
                    lines.append(f"{label} [TABLE]: " + " ; ".join(t_rows[:25]))
                    continue
            val_clean = " ".join(re.sub(r"<[^>]+>", " ", raw_unesc).split()).strip()
            if not val_clean:
                continue
            u_ref = elem.attrib.get("unitRef", "")
            u_desc = unit_map.get(u_ref, u_ref)
            disp = val_clean
            if re.fullmatch(r"-?\d+(?:\.\d+)?", val_clean) and not re.search(r"(code|scrip|cin|isin|pin|phone|year|date|number|no|serial)", tag_local, flags=re.I):
                try:
                    nf = float(val_clean)
                    scale_attr = elem.attrib.get("scale")
                    nf_scaled = nf * (10 ** int(scale_attr)) if (scale_attr and re.fullmatch(r"-?\d+", str(scale_attr).strip())) else nf
                    if abs(nf_scaled) >= 10000000 and ("inr" in u_desc.lower() or not u_desc):
                        disp = f"{val_clean} (= ₹{nf_scaled / 10000000.0:,.2f} Cr)"
                    elif "lakh" in tag_local.lower() and abs(nf) >= 1:
                        disp = f"{val_clean} Lakhs (= ₹{nf / 100.0:,.2f} Cr)"
                    elif u_desc and "inr" in u_desc.lower():
                        disp = f"{val_clean} ({u_desc})"
                except Exception:
                    pass
            ln = f"{label}: {disp}"
            if ln not in lines:
                lines.append(ln)
        return "\n".join(lines)[:max_chars]
    except Exception:
        return ""


def enrich_item_details(entry: dict) -> str:
    """
    Fetches concrete details for:
      1) SEBI, RBI, and PIB press releases / circulars / board decisions (HTML + iframe PDF + direct PDF).
      2) BSE/NSE corporate filings when the RSS summary is too short/vague and links directly to a PDF.
    """
    link = str(entry.get("link") or "").strip()
    feed_name = str(entry.get("feed_name") or "").lower()
    scope = str(entry.get("scope") or "").lower()
    title = str(entry.get("title") or "").strip()
    base_summary = str(entry.get("summary") or "").strip()
    if not link or not link.startswith("http"):
        return base_summary

    low_link = link.lower()
    is_reg_or_macro = (
        scope in ("reg", "macro")
        or "sebi" in feed_name
        or "sebi.gov.in" in low_link
        or "rbi" in feed_name
        or "rbi.org.in" in low_link
        or "pib" in feed_name
        or "pib.gov.in" in low_link
    )
    is_stock_doc = (
        scope == "stock"
        and (
            low_link.endswith((".pdf", ".xml", ".xbrl", ".zip"))
            or ".aspx" in low_link
            or "attachlive" in low_link
            or "corpfiling" in low_link
            or "announcements" in low_link
        )
    )
    if not is_reg_or_macro and not is_stock_doc:
        return base_summary

    hdrs = dict(HEADERS)
    if "sebi.gov.in" in low_link:
        hdrs["Referer"] = "https://www.sebi.gov.in/"
    elif "rbi.org.in" in low_link:
        hdrs["Referer"] = "https://www.rbi.org.in/"
    elif "bseindia.com" in low_link:
        hdrs["Referer"] = "https://www.bseindia.com/"
    elif "nseindia.com" in low_link:
        hdrs["Referer"] = "https://www.nseindia.com/"

    try:
        timeout_sec = 12 if is_reg_or_macro else 8
        r = requests.get(link, headers=hdrs, timeout=timeout_sec)
        if r.status_code != 200 or not r.content:
            return base_summary
        ctype = (r.headers.get("Content-Type") or "").lower()
        # 0. ZIP archives containing PDF or XML/XBRL attachments
        if r.content[:2] == b"PK" or low_link.endswith(".zip") or "zip" in ctype:
            try:
                with zipfile.ZipFile(io.BytesIO(r.content)) as zf:
                    z_parts = []
                    for nm in zf.namelist():
                        if nm.lower().endswith(".pdf"):
                            t = _extract_pdf_text_bytes(zf.read(nm), max_chars=15000, max_pages=20, section_aware=True) or _ocr_scanned_pdf_with_gemini(zf.read(nm))
                            if t:
                                z_parts.append(t)
                        elif nm.lower().endswith((".xml", ".xbrl")):
                            t = _extract_xbrl_xml_bytes(zf.read(nm), max_chars=15000)
                            if t:
                                z_parts.append(t)
                        if len(z_parts) >= 2:
                            break
                    if z_parts:
                        return f"{base_summary} | Filing points: " + " | ".join(z_parts)[:16000]
            except Exception:
                pass

        # 1. Direct PDF (with automatic Gemini OCR fallback if scanned!)
        if low_link.endswith(".pdf") or "application/pdf" in ctype or r.content[:4] == b"%PDF":
            max_pg = 24 if is_reg_or_macro else 12
            max_ch = 16000 if is_reg_or_macro else 12000
            pdf_txt = _extract_pdf_text_bytes(r.content, max_chars=max_ch, max_pages=max_pg, section_aware=True)
            if len(pdf_txt) < 120:
                pdf_txt = _ocr_scanned_pdf_with_gemini(r.content) or pdf_txt
            if pdf_txt and len(pdf_txt) > 60:
                cap_out = 16200 if is_reg_or_macro else 12200
                return f"{base_summary} | Filing points: {pdf_txt}"[:cap_out]
            return base_summary

        # 2. Direct XML / XBRL corporate filing
        stripped_b = r.content.lstrip()
        if low_link.endswith((".xml", ".xbrl")) or "xml" in ctype or stripped_b.startswith((b"<?xml", b"<xbrli:")):
            xml_txt = _extract_xbrl_xml_bytes(r.content, max_chars=14000)
            if xml_txt and len(xml_txt) > 60:
                return f"{base_summary} | XML/XBRL Filing points: {xml_txt}"[:14200]

        if not is_reg_or_macro:
            tbl_rows = _extract_html_tables_structured(r.text)
            raw_txt = strip_html(r.text)
            raw_txt = re.sub(r"\bCIN\s*[:\-]?\s*[A-Z0-9]{15,25}\b", " ", raw_txt, flags=re.I)
            raw_txt = " ".join(raw_txt.split()).strip()
            tbl_prefix = ("[FILING TABLE: " + " ; ".join(tbl_rows[:35])[:4500] + "] ") if tbl_rows else ""
            if len(raw_txt) > 80 or tbl_prefix:
                return f"{base_summary} | Filing points: {tbl_prefix}{raw_txt[:6500]}"[:11500]
            return base_summary

        raw_html = r.text
        # 1. Detect SEBI iframe PDF viewer (?file=https://...pdf) OR direct href/src PDF link
        pdf_url = ""
        iframe_file_m = re.search(r'[?&]file=([^&"\x27\s>]+\.pdf)', raw_html, flags=re.I)
        if iframe_file_m:
            pdf_url = urllib.parse.unquote(iframe_file_m.group(1))
        if not pdf_url:
            pdf_m = re.search(r'(?:href|src)=["\x27]([^"\x27]*\.pdf[^"\x27]*)["\x27]', raw_html, flags=re.I)
            if pdf_m:
                pdf_url = urllib.parse.urljoin(link, pdf_m.group(1))
        if pdf_url:
            if not pdf_url.startswith("http"):
                pdf_url = urllib.parse.urljoin(link, pdf_url)
            try:
                pr = requests.get(pdf_url, headers=hdrs, timeout=12)
                if pr.status_code == 200 and pr.content:
                    pdf_txt = _extract_pdf_text_bytes(pr.content, max_chars=16000, max_pages=24, section_aware=True)
                    if pdf_txt and len(pdf_txt) > 60:
                        return f"{base_summary} | Circular/PR details: {pdf_txt}"[:16200]
            except Exception:
                pass

        # 2. Extract cleaned main text + HTML tables from official press release (SEBI, RBI, PIB, DRDO, MoD)
        body_m = re.search(r"<body[^>]*>(.*?)</body>", raw_html, flags=re.I | re.S)
        body_src = body_m.group(1) if body_m else raw_html
        body_src = re.sub(r"<(script|style|nav|header|footer|noscript|aside|form)[^>]*>.*?</\1>", " ", body_src, flags=re.I | re.S)
        tbl_rows_txt = []
        for tbl_m in re.findall(r"<table\b[^>]*>(.*?)</table>", body_src, flags=re.I | re.S)[:5]:
            for tr_m in re.findall(r"<tr\b[^>]*>(.*?)</tr>", tbl_m, flags=re.I | re.S)[:18]:
                cells = [strip_html(c).strip() for c in re.findall(r"<t[hd]\b[^>]*>(.*?)</t[hd]>", tr_m, flags=re.I | re.S)]
                cells = [c for c in cells if c]
                if len(cells) >= 2:
                    tbl_rows_txt.append(" | ".join(cells[:7]))
        tbl_blob = (" [DATA TABLE: " + " ; ".join(tbl_rows_txt)[:3200] + "] ") if tbl_rows_txt else ""
        clean_txt = strip_html(body_src)
        clean_txt = re.sub(r"\b(skip to main content|screen reader access|home|about us|legal|sitemap|archive|print this page)\b", " ", clean_txt, flags=re.I)
        clean_txt = " ".join(clean_txt.split()).strip()
        if len(clean_txt) > 100 or tbl_blob:
            idx = clean_txt.lower().find(title[:35].lower()) if len(title) >= 35 else -1
            snippet = clean_txt[idx:idx + 6500] if idx >= 0 else clean_txt[:6500]
            combined_out = f"{base_summary} | Key details: {snippet}{tbl_blob}".strip()
            return combined_out[:9000]
    except Exception:
        pass
    return base_summary


def fetch_single_rss_feed(feed_cfg: dict) -> list[dict]:
    url = feed_cfg["url"]
    name = feed_cfg["name"]
    scope = feed_cfg["scope"]
    base_prio = feed_cfg["priority"]
    hdrs = dict(HEADERS)
    if "bseindia.com" in url.lower():
        hdrs.update({"Referer": "https://www.bseindia.com/", "Origin": "https://www.bseindia.com"})
    elif "nseindia.com" in url.lower():
        hdrs.update({"Referer": "https://www.nseindia.com/"})
    elif "pib.gov.in" in url.lower():
        hdrs.update({"Referer": "https://www.pib.gov.in/"})

    entries = []
    try:
        r = requests.get(url, headers=hdrs, timeout=14)
        if r.status_code != 200 or not r.content:
            return entries
        raw_bytes = r.content.lstrip()
        if not raw_bytes.startswith(b"<"):
            return entries
        root = ET.fromstring(raw_bytes)
        nodes = [n for n in root.iter() if n.tag.rsplit("}", 1)[-1].lower() in ("item", "entry")]
        today_date = get_ist_now().date()
        for node in nodes[:100]:
            title = strip_html(_xml_child_text(node, {"title"}))
            summary = strip_html(_xml_child_text(node, {"description", "summary", "content", "encoded"}))
            link = _xml_child_text(node, {"link"}).strip()
            if not link:
                for ch in list(node):
                    tag_l = ch.tag.rsplit("}", 1)[-1].lower()
                    if tag_l == "link" and ch.attrib.get("href"):
                        link = ch.attrib["href"].strip()
                        break
                    if tag_l == "enclosure" and ch.attrib.get("url"):
                        link = ch.attrib["url"].strip()
                        break
            if not link:
                for alt_tag in ("attachment", "attachmentname", "pdfurl", "xmlurl", "guid"):
                    cand_l = _xml_child_text(node, {alt_tag}).strip()
                    if cand_l.startswith("http"):
                        link = cand_l
                        break
                    if alt_tag in ("attachment", "attachmentname") and cand_l and "bseindia.com" in url.lower():
                        link = f"https://www.bseindia.com/xml-data/corpfiling/AttachLive/{cand_l.lstrip('/')}"
                        break
            pub_raw = _xml_child_text(node, {"pubdate", "published", "updated", "date"})
            dt = parse_rss_datetime(pub_raw)
            if dt is not None and dt.date() != today_date:
                continue
            if has_older_date_in_url(link, today_date):
                continue
            if not title:
                continue
            # If a SEBI/RBI/PIB feed publishes a date-only pubDate (00:00:00),
            # use current IST time for sorting so it does not sink below afternoon stock filings.
            has_clock_time = bool(re.search(r"\d{1,2}:\d{2}", str(pub_raw or "")))
            if dt is None or (not has_clock_time and dt.hour == 0 and dt.minute == 0 and dt.second == 0):
                eff_dt = get_ist_now()
            else:
                eff_dt = dt
            entries.append({
                "feed_name": name,
                "scope": scope,
                "priority": base_prio,
                "title": title[:260],
                "summary": summary[:450] or title[:260],
                "link": link,
                "scrip_code": _xml_child_text(node, {"scripcode"}) or "",
                "dt": eff_dt,
                "has_clock_time": has_clock_time,
            })
    except Exception as exc:
        print(f"   ℹ️ Feed warning [{name}]: {exc}")
    return entries


def fetch_bse_api_today_backup() -> list[dict]:
    items = []
    today_ymd = get_ist_now().strftime("%Y%m%d")
    hdrs = dict(HEADERS)
    hdrs.update({"Referer": "https://www.bseindia.com/", "Origin": "https://www.bseindia.com", "Accept": "application/json,*/*"})
    for page_no in range(1, 5):
        api_url = (
            f"https://api.bseindia.com/BseIndiaAPI/api/AnnSubCategoryGetData/w"
            f"?pageno={page_no}&strCat=-1&strPrevDate={today_ymd}&strScrip=&strSearch=P&strToDate={today_ymd}&strType=C&subcategory=-1"
        )
        try:
            r = requests.get(api_url, headers=hdrs, timeout=12)
            if r.status_code != 200:
                break
            rows = (r.json() or {}).get("Table", [])
            if not rows:
                break
            for row in rows:
                comp = str(row.get("SLONGNAME") or "").strip()
                subj = str(row.get("NEWSSUB") or row.get("HEADLINE") or "").strip()
                more = str(row.get("MORE") or "").strip()
                subcat = str(row.get("SUBCATNAME") or "").strip()
                attach = str(row.get("ATTACHMENTNAME") or "").strip()
                xml_name = str(row.get("XML_NAME") or row.get("XBRL_URL") or "").strip()
                ns_url = str(row.get("NSURL") or "").strip()
                scrip = str(row.get("SCRIP_CD") or "").strip()
                if not comp or not subj:
                    continue
                dt_raw = str(row.get("NEWS_DT") or row.get("DT_TM") or "").strip()
                row_dt = parse_rss_datetime(dt_raw) if dt_raw else None
                if row_dt is not None and row_dt.date() != get_ist_now().date():
                    continue
                if attach:
                    link = attach if attach.startswith("http") else f"https://www.bseindia.com/xml-data/corpfiling/AttachLive/{attach.lstrip('/')}"
                elif xml_name:
                    link = xml_name if xml_name.startswith("http") else f"https://www.bseindia.com/xml-data/corpfiling/AttachLive/{xml_name.lstrip('/')}"
                elif ns_url.startswith("http"):
                    link = ns_url
                else:
                    link = ""
                items.append({
                    "feed_name": "BSE Announcements",
                    "scope": "stock",
                    "priority": 90,
                    "title": f"{comp} - {strip_html(subj)}"[:260],
                    "summary": strip_html(f"{subcat} | {more or subj}")[:450],
                    "link": link,
                    "scrip_code": scrip,
                    "dt": row_dt or get_ist_now(),
                })
        except Exception:
            break
    return items


# ==============================================================================
# 7. SCREENER MARKET CAP CHECK (STRICT LARGE / MID / SMALL CAP >= ₹500 CR)
# ==============================================================================
def classify_market_cap(mcap_cr):
    if mcap_cr is None:
        return "UNKNOWN"
    if mcap_cr >= 20000:
        return "Large Cap"
    if mcap_cr >= 5000:
        return "Mid Cap"
    if mcap_cr >= MIN_MARKET_CAP_CR:
        return "Small Cap"
    return "Micro Cap"


def _company_names_match(query_name: str, cand_name: str) -> bool:
    stop = {"limited", "ltd", "private", "pvt", "the", "of", "and", "co", "company", "corp", "corporation", "india", "ind"}
    def toks(s):
        return [w for w in re.sub(r"[^a-z0-9\s]", " ", str(s or "").lower()).split() if w not in stop and len(w) >= 2]
    qm, cm = toks(query_name), toks(cand_name)
    if not qm or not cm:
        return False
    matched = sum(1 for qw in qm if any(qw == cw or (min(len(qw), len(cw)) >= 4 and (cw.startswith(qw) or qw.startswith(cw))) for cw in cm))
    if matched and (len(qm) == 1 or (matched / len(qm)) >= 0.6):
        return True
    return difflib.SequenceMatcher(None, "".join(qm), "".join(cm)).ratio() >= 0.80


def get_market_cap_info(company_query: str, scrip_code: str = "") -> dict:
    clean_q = re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", str(company_query or ""), flags=re.I)
    clean_q = " ".join(re.sub(r"[^A-Za-z0-9\s&]", " ", clean_q).split()).strip()
    scrip_code = re.sub(r"\D", "", str(scrip_code or "")).strip()
    empty = {"found": False, "mcap_cr": None, "category": "UNKNOWN", "screener_name": "", "transient_error": False}
    if len(clean_q) < 2 and len(scrip_code) != 6:
        return dict(empty)
    cache_key = f"{scrip_code}|{clean_q.lower()}"
    if cache_key in MARKET_CAP_CACHE:
        return MARKET_CAP_CACHE[cache_key]

    res = dict(empty)
    try:
        comp_path, comp_name = "", clean_q
        if len(scrip_code) == 6:
            r = requests.get(f"https://www.screener.in/api/company/search/?q={scrip_code}", headers=HEADERS, timeout=10)
            if r.status_code == 200 and isinstance(r.json(), list) and r.json():
                comp_path = r.json()[0].get("url", "")
                comp_name = r.json()[0].get("name", clean_q)
            if not comp_path:
                comp_path = f"/company/{scrip_code}/"
        if not comp_path and len(clean_q) >= 3:
            r = requests.get(f"https://www.screener.in/api/company/search/?q={urllib.parse.quote(clean_q)}", headers=HEADERS, timeout=10)
            if r.status_code == 200 and isinstance(r.json(), list):
                for item in r.json()[:6]:
                    if item.get("url") and _company_names_match(company_query, item.get("name", "")):
                        comp_path = item["url"]
                        comp_name = item.get("name", clean_q)
                        break
        if comp_path:
            page_url = comp_path if comp_path.startswith("http") else f"https://www.screener.in{comp_path}"
            pr = requests.get(page_url, headers=HEADERS, timeout=12)
            if pr.status_code == 200:
                txt = pr.text
                h1_m = re.search(r"<h1[^>]*>(.*?)</h1>", txt, flags=re.I | re.S)
                if h1_m and strip_html(h1_m.group(1)):
                    comp_name = strip_html(h1_m.group(1)).strip()
                if len(scrip_code) != 6 and not _company_names_match(company_query, comp_name):
                    MARKET_CAP_CACHE[cache_key] = res
                    return res
                ul_m = re.search(r'<ul[^>]*id=["\']top-ratios["\'][^>]*>(.*?)</ul>', txt, flags=re.I | re.S)
                if ul_m:
                    for li in re.findall(r"<li\b[^>]*>(.*?)</li>", ul_m.group(1), flags=re.I | re.S):
                        if "market cap" in strip_html(li).lower():
                            num_m = re.search(r'<span[^>]*class=["\'][^"\']*\bnumber\b[^"\']*["\'][^>]*>\s*([0-9,\.]+)\s*</span>', li, flags=re.I)
                            if num_m:
                                mcap_val = float(num_m.group(1).replace(",", ""))
                                res = {
                                    "found": True,
                                    "mcap_cr": mcap_val,
                                    "category": classify_market_cap(mcap_val),
                                    "screener_name": comp_name,
                                }
                                break
    except Exception:
        res["transient_error"] = True
        return res
    MARKET_CAP_CACHE[cache_key] = res
    return res


def classify_news_category(scope: str, feed_name: str, blob: str) -> str:
    low = blob.lower()
    if scope == "macro":
        if any(k in low for k in ("trade", "fta", "tariff", "export", "import", "bilateral", "cepa")):
            return "Trade Deal & Exports"
        return "Govt Policy & Economy"
    if any(k in low for k in ("ipo", "drhp", "rhp", "new listing", "listing of", "offer for sale", "fpo")):
        return "IPO & New Listing"
    if any(k in low for k in ("reclassification", "large cap", "mid cap", "nifty", "sensex", "msci", "ftse", "index")):
        return "Index & Cap Shift"
    if any(k in low for k in ("buyback", "dividend", "bonus", "stock split", "sub-division", "rights issue", "qip", "preferential")):
        return "Corporate Action / Share Issue"
    if any(k in low for k in ("merger", "demerger", "acquisition", "joint venture", "subsidiary", "launch")):
        return "M&A / New Launch"
    if is_result_date_intimation(blob, feed_name=feed_name):
        return "Result Date / Board Meeting"
    if scope == "reg" or any(k in low for k in ("sebi", "rbi", "penalty", "show cause", "notice", "circular", "gst demand", "tax demand", "nclt")):
        return "Regulator / Exchange Notice"
    if "result" in low or "result" in feed_name.lower():
        return "Quarterly Results"
    if EXCLUDED_ORDER_RE.search(blob):
        return "Order / Contract"
    if "insider" in feed_name.lower() or "shareholding" in feed_name.lower() or "promoter" in low:
        return "Promoter / Shareholding"
    return "Corporate Update"


def detect_news_sentiment(category: str, blob: str) -> str:
    """Factual pre-classification into 'positive' or 'negative' based on verified filing event."""
    if NEGATIVE_SIGNAL_RE.search(str(blob or "")):
        return "negative"
    if category == "Regulator / Exchange Notice" and re.search(
        r"\b(penalty|fine|notice|order|demand|ban|suspend|default|downgrade|caution|warning|asm|gsm)\b",
        str(blob or ""),
        flags=re.I,
    ):
        return "negative"
    return "positive"


def extract_entity_from_entry(entry: dict) -> str:
    scope, feed_name, title = entry["scope"], entry["feed_name"], entry["title"]
    if scope == "macro":
        return "Govt of India (PIB)"
    if "SEBI" in feed_name:
        return "SEBI"
    if "RBI" in feed_name:
        return "Reserve Bank of India"
    if "BSE Notices" in feed_name or "BSE Sensex" in feed_name:
        return "BSE Exchange"
    if "NSE Circulars" in feed_name:
        return "NSE Exchange"
    part = re.split(r"\s[-–—:|]\s", title, maxsplit=1)[0].strip()
    part = re.sub(r"\(\d{5,6}\)", "", part).strip()
    return clean_short_name(part or title[:28], max_len=30)



def _tokenize_story_for_dedup(text: str) -> set[str]:
    stop = {
        "the", "and", "for", "with", "from", "into", "that", "this", "what", "how", "why",
        "today", "latest", "official", "update", "updates", "news", "market", "stock", "stocks",
        "share", "shares", "india", "indian", "limited", "ltd", "private", "pvt", "dec", "jan",
        "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "2025", "2026", "2027",
        "rs", "inr", "crore", "lakh", "under", "rules", "data", "report", "brief",
    }
    return {w for w in re.findall(r"[a-z0-9]+", str(text or "").lower()) if len(w) >= 3 and w not in stop}


def is_story_already_on_live_website(entity: str, raw_title: str, recent_posts: list[dict], exclude_slugs: set = None) -> tuple[bool, str]:
    """
    CROSS-BOT LIVE WEBSITE DUPLICATE CHECK ("પહેલા જુવે પછી પોસ્ટ કરે"):
    Checks recent live posts on marketmunafa.com (from BOTH daily_market_news_bot & market_pulse_bot)
    so the exact same SEBI / RBI / PIB / Stock story is NEVER published twice!
    """
    if not recent_posts:
        return False, ""
    excl = {str(s or "").strip().lower() for s in (exclude_slugs or set()) if s}
    cand_toks = _tokenize_story_for_dedup(f"{entity} {raw_title}")
    ent_clean = re.sub(r"[^a-z0-9]+", "", re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", str(entity or "").lower()))
    cand_norm = re.sub(r"[^a-z0-9]+", " ", f"{entity} {raw_title}".lower()).strip()
    if len(cand_toks) < 2:
        return False, ""

    for rp in recent_posts[:100]:
        if not isinstance(rp, dict):
            continue
        rp_slug = re.sub(r"\.html?$", "", str(rp.get("slug") or rp.get("url") or "").strip().lower().rstrip("/").rsplit("/", 1)[-1])
        if rp_slug and rp_slug in excl:
            continue
        rp_title = str(rp.get("title") or "").strip()
        rp_blob = f"{rp_title} {rp_slug.replace('-', ' ')}"
        rp_toks = _tokenize_story_for_dedup(rp_blob)
        if not rp_toks:
            continue
        overlap = cand_toks & rp_toks
        sim_ratio = difflib.SequenceMatcher(None, cand_norm[:90], re.sub(r"[^a-z0-9]+", " ", rp_title.lower())[:90]).ratio()
        # Same specific headline or strong multi-token topic match (e.g. RBI Money Market / Yes Bank Fund Raise / SEBI Board Meeting)
        if sim_ratio >= 0.62:
            return True, rp_title[:75]
        if len(overlap) >= 4 and (len(overlap) / max(1, min(len(cand_toks), len(rp_toks)))) >= 0.55:
            return True, rp_title[:75]
        if ent_clean and len(ent_clean) >= 4 and ent_clean in re.sub(r"[^a-z0-9]+", "", rp_blob.lower()):
            if len(overlap) >= 3:
                return True, rp_title[:75]
    return False, ""


def filter_and_select_new_items(raw_entries: list[dict], conn, existing_items: list[dict], recent_posts: list[dict] = None) -> list[dict]:
    today_str = get_ist_now().strftime("%Y-%m-%d")
    today_date = get_ist_now().date()
    existing_fps = {make_title_fingerprint(str(ex.get("raw_title") or "")) for ex in existing_items if ex.get("raw_title")}
    existing_links = {normalize_link_key(str(ex.get("link") or "")) for ex in existing_items if ex.get("link")}
    seen_entity_cat_today = {(re.sub(r"[^a-z0-9]+", "", str(ex.get("entity") or "").lower()), str(ex.get("category") or "").lower()) for ex in existing_items}

    # Always process SEBI / RBI / PIB FIRST so high-volume BSE/NSE stock feeds can NEVER starve them
    raw_entries.sort(
        key=lambda x: (1 if _is_priority_regulatory(x) else 0, x.get("priority", 0), x.get("dt", get_ist_now())),
        reverse=True,
    )
    selected = []

    for entry in raw_entries:
        is_prio_reg = _is_priority_regulatory(entry)
        if len(selected) >= MAX_NEW_ITEMS_PER_RUN and not is_prio_reg:
            break
        title, summary, scope = entry["title"], entry["summary"], entry["scope"]
        link = str(entry.get("link") or "").strip()
        blob = f"{title} {summary}"

        # Block any entry whose filing date or URL timestamp belongs to a previous date
        entry_dt = entry.get("dt")
        if entry_dt is not None and entry_dt.date() != today_date:
            continue
        if has_older_date_in_url(link, today_date):
            continue

        uid, link_key, title_fp = make_permanent_item_uid(title, link)

        # Already present in today's active post -> skip
        if (title_fp and title_fp in existing_fps) or (link_key and link_key in existing_links):
            continue

        # Permanent cross-date deduplication:
        # - For normal stocks: never re-add once seen.
        # - For SEBI/RBI/PIB: block forever if seen on an OLDER date, but ALLOW recovering today's item
        #   if it is currently missing from daily_state["items"] (e.g., evicted in an earlier run).
        if is_prio_reg:
            if is_item_seen_on_older_date(conn, uid, today_str, link_key=link_key, title_fp=title_fp):
                continue
        else:
            if is_item_seen(conn, uid, link_key=link_key, title_fp=title_fp):
                continue

        if scope == "macro":
            if not PIB_MARKET_ECONOMY_RE.search(blob):
                continue
        elif scope == "reg":
            is_sebi_feed = "sebi" in str(entry.get("feed_name") or "").lower()
            if is_sebi_feed:
                # Skip routine SEBI admin/inspection/settlement/tender notices — keep only genuinely investor-relevant SEBI circulars, board meetings & major orders!
                if SEBI_ROUTINE_ADMIN_NOISE_RE.search(blob) or not REG_HIGH_IMPACT_RE.search(blob):
                    mark_item_seen(conn, uid, today_str, title, link_key=link_key, title_fp=title_fp)
                    continue
            else:
                if REG_ROUTINE_NOISE_RE.search(blob) or not REG_HIGH_IMPACT_RE.search(blob):
                    continue
        else:
            if is_excluded_order_or_declared_result(blob, feed_name=entry["feed_name"]):
                mark_item_seen(conn, uid, today_str, title, link_key=link_key, title_fp=title_fp)
                continue
            if STOCK_ROUTINE_NOISE_RE.search(blob) or is_minor_tax_or_penalty_noise(blob):
                mark_item_seen(conn, uid, today_str, title, link_key=link_key, title_fp=title_fp)
                continue
            if not (STOCK_HIGH_IMPACT_RE.search(blob) or is_result_date_intimation(blob, feed_name=entry["feed_name"])):
                continue

        entity = extract_entity_from_entry(entry)
        category = classify_news_category(scope, entry["feed_name"], blob)
        cap_label = "Policy / Macro" if scope == "macro" else ("Regulatory" if scope == "reg" else "Listed")
        mcap_cr = 0.0

        # Cap Result Date / Board Meeting notifications to top Large Caps only (max 3/day) so they never flood!
        result_date_cnt_today = sum(
            1 for ex in (existing_items + selected)
            if isinstance(ex, dict) and ex.get("category") == "Result Date / Board Meeting"
        )
        if category == "Result Date / Board Meeting" and result_date_cnt_today >= MAX_RESULT_DATE_ITEMS_PER_DAY:
            continue

        # Strict Market Cap filter (>= ₹2,000 Cr default; >= ₹20,000 Cr Large Cap for Result Date intimations!)
        if scope == "stock" and category != "IPO & New Listing":
            scrip_m = re.search(r"\b(5\d{5})\b", title)
            scrip = entry.get("scrip_code") or (scrip_m.group(1) if scrip_m else "")
            m_info = get_market_cap_info(entity, scrip_code=scrip)
            req_mcap = RESULT_DATE_MIN_MCAP_CR if category == "Result Date / Board Meeting" else MIN_MARKET_CAP_CR
            if not m_info["found"] or (m_info["mcap_cr"] or 0) < req_mcap or m_info["category"] not in ("Large Cap", "Mid Cap", "Small Cap"):
                if not m_info.get("transient_error"):
                    mark_item_seen(conn, uid, today_str, title, link_key=link_key, title_fp=title_fp)
                continue
            entity = clean_short_name(m_info["screener_name"] or entity, max_len=30)
            cap_label = m_info["category"]
            mcap_cr = float(m_info["mcap_cr"] or 0)

        entity_norm_key = re.sub(r"[^a-z0-9]+", "", entity.lower())
        if scope == "stock" and (
            category in ("Order / Contract", "Quarterly Results")
            or any(ek == entity_norm_key for ek, _ in seen_entity_cat_today)
        ):
            mark_item_seen(conn, uid, today_str, title, link_key=link_key, title_fp=title_fp)
            continue

        enriched_summary = enrich_item_details(entry)
        full_check_blob = f"{title} {enriched_summary[:1400]}"
        if scope == "stock" and (
            is_excluded_order_or_declared_result(full_check_blob, feed_name=entry["feed_name"])
            or is_minor_tax_or_penalty_noise(full_check_blob)
        ):
            mark_item_seen(conn, uid, today_str, title, link_key=link_key, title_fp=title_fp)
            continue

        # Cross-bot live-website duplicate shield for RBI/PIB/SEBI & stock stories already posted separately
        if recent_posts:
            dup_live, dup_ref = is_story_already_on_live_website(entity, title, recent_posts, exclude_slugs={get_daily_slug()})
            if dup_live and _is_priority_regulatory(entry):
                print(f"   ⏭️ Cross-bot live check skipped already-published regulatory story: {title[:65]} (live: {dup_ref[:55]})")
                mark_item_seen(conn, uid, today_str, title, link_key=link_key, title_fp=title_fp)
                continue

        seen_entity_cat_today.add((entity_norm_key, category.lower()))
        if title_fp:
            existing_fps.add(title_fp)
        if link_key:
            existing_links.add(link_key)
        mark_item_seen(conn, uid, today_str, title, link_key=link_key, title_fp=title_fp)

        sentiment = detect_news_sentiment(category, f"{blob} {enriched_summary[:600]}")
        ev_dt = entry.get("dt") or get_ist_now()
        imp_score = score_news_importance(scope, category, cap_label, mcap_cr, full_check_blob)
        selected.append({
            "id": f"mkt_{uid[:10]}",
            "entity": entity,
            "category": category,
            "sentiment": sentiment,
            "cap_label": cap_label,
            "market_cap_cr": mcap_cr,
            "source": entry["feed_name"],
            "raw_title": title,
            "raw_summary": enriched_summary,
            "link": entry.get("link") or "",
            "time_ist": ev_dt.strftime("%I:%M %p IST"),
            "event_ts": ev_dt.timestamp(),
            "added_ts": time.time(),
            "priority": imp_score,
        })

    return selected


# ==============================================================================
# 8. GEMINI 100% HUMAN + GOOGLE DISCOVER / NEWS QUALITY ENGINE
# ==============================================================================
def get_gemini_keys() -> list[str]:
    raw_keys = [
        os.environ.get("GEMINI_API_KEY_1", ""),
        os.environ.get("GEMINI_API_KEY_2", ""),
        os.environ.get("GEMINI_API_KEY", ""),
        os.environ.get("GEMINI_API_KEYS", ""),
    ]
    keys = []
    for rk in raw_keys:
        for k in re.split(r"[\s,;]+", rk):
            if len(k.strip()) > 10 and k.strip() not in keys:
                keys.append(k.strip())
    if not keys:
        raise ValueError("No GEMINI_API_KEY found in environment secrets.")
    return keys


def parse_json_safely(raw_text: str):
    if not raw_text:
        return None
    txt = re.sub(r"^```json\s*|\s*```$", "", str(raw_text).strip(), flags=re.I).strip()
    m = re.search(r"\{.*\}", txt, flags=re.DOTALL)
    cand = m.group(0) if m else txt
    for strict_mode in (True, False):
        try:
            return json.loads(cand, strict=strict_mode)
        except Exception:
            pass
    try:
        return json.loads(re.sub(r",\s*([}\]])", r"\1", cand), strict=False)
    except Exception:
        return None


def call_gemini_json(prompt: str, temperature: float = 0.35, label: str = "JSON") -> dict:
    if not GEMINI_LIMITER.wait_and_record():
        raise DailyGeminiQuotaExhausted(f"Daily Gemini limit ({GEMINI_MAX_PER_DAY}/day) reached.")
    keys = get_gemini_keys()
    last_err = None
    for attempt in range(1, 4):
        for key in keys:
            try:
                client = genai.Client(api_key=key)
                resp = client.models.generate_content(
                    model=ACTIVE_MODEL,
                    contents=prompt,
                    config=types.GenerateContentConfig(response_mime_type="application/json", temperature=temperature),
                )
                parsed = parse_json_safely((resp.text or "").strip())
                if isinstance(parsed, dict):
                    return parsed
            except Exception as exc:
                last_err = exc
                wait_s = 3.0 * attempt if "429" in str(exc) or "resource_exhausted" in str(exc).lower() else 1.5
                time.sleep(wait_s)
        print(f"   ⚠️ [{label}] Retry {attempt}/3...")
    raise RuntimeError(f"[{label}] Gemini JSON failed: {last_err}")


RAW_FILING_DUMP_RE = re.compile(
    r"(?:Filing\s+points\s*:|Announcement\s+under\s+Regulation\s+30|Disclosure\s+under\s+Regulation\s+30|\bCIN\s*:\s*[A-Z0-9]{12,}|"
    r"Dear\s+Sir\s*/?\s*Madam|Regd\.?\s+Office\s*:|Phiroze\s+Jeejeebhoy\s+Towers|"
    r"Disclosure\s+under\s+Part\s+A|Schedule\s+III\s+read\s+with\s+Regulation|read\s+with\s+Schedule\s+III|"
    r"Listing\s+Obligations\s+and\s+Disclosure\s+Requirements|Receipt\s+of\s+Observation\s+Letters)",
    flags=re.I,
)

LEGAL_BOILERPLATE_KP_RE = re.compile(
    r"(?:regulation\s+\d+|schedule\s+iii|listing\s+obligations\s+and\s+disclosure|lodr|"
    r"receipt\s+of\s+observation\s+letter|disclosure\s+under|intimation\s+under|pursuant\s+to|"
    r"sebi\s*\([^\)]*regulations[^\)]*\)|regulations,?\s*2015|hereby\s+inform|"
    r"રેગ્યુલેશન\s*30|શેડ્યૂલ\s*iii|रेगुलेशन\s*30|शेड्यूल\s*iii)",
    flags=re.I,
)


def _is_multi_decision_regulatory_item(item: dict) -> bool:
    """Only multi-decision SEBI / RBI / PIB releases should display a separate bullet takeaway box."""
    if not isinstance(item, dict):
        return False
    src_low = str(item.get("source") or "").lower()
    ent_low = str(item.get("entity") or "").lower()
    return (
        any(k in src_low for k in ("sebi", "rbi", "pib"))
        or ent_low in ("sebi", "reserve bank of india", "govt of india (pib)")
    )


def _is_kp_in_target_lang(kp: str, lang_code: str) -> bool:
    s = str(kp or "").strip()
    if len(s) < 8:
        return False
    if RAW_FILING_DUMP_RE.search(s) or LEGAL_BOILERPLATE_KP_RE.search(s):
        return False
    if lang_code == "en":
        return True
    rng = SCRIPT_RANGES[lang_code]
    ind = len(re.findall(f"[{rng}]", s))
    lat = len(re.findall(r"[A-Za-z]", s))
    # Strictly block English sentences leaking into Gujarati/Hindi/Tamil/Telugu key_points!
    return (ind >= 8) and ((ind / max(ind + lat, 1)) >= 0.45)


def clean_and_filter_key_points(raw_kps, lang_code: str, item: dict) -> list[str]:
    """
    Guarantees clean, human-style cards:
      1) Normal company announcements NEVER show a robotic 'Key Points' box (returns []).
      2) For SEBI/RBI/PIB multi-decision releases, strips legal boilerplate and drops any
         English-leaked bullet on Indic pages.
    """
    if not _is_multi_decision_regulatory_item(item):
        return []
    cleaned = []
    for kp in (raw_kps or []):
        s = " ".join(str(kp or "").split()).strip(" •-*")
        if _is_kp_in_target_lang(s, lang_code):
            cleaned.append(s)
    return cleaned[:4]


def resolve_brief_for_item(item: dict, raw_idx: int, briefs_list: list, total_items: int) -> dict:
    """
    Bulletproof mapper matching an AI-generated brief back to its source item so mismatched
    or reformatted IDs from Gemini NEVER cause empty dicts / raw English PDF dumps!
    """
    if not isinstance(briefs_list, list) or not briefs_list:
        return {}
    item_id = str(item.get("id") or "").strip().lower()
    item_no = raw_idx + 1
    ent_norm = re.sub(r"[^a-z0-9]+", "", str(item.get("entity") or "").lower())

    # 1. Exact ID match
    for b in briefs_list:
        if isinstance(b, dict) and item_id and str(b.get("id") or "").strip().lower() == item_id:
            return b

    # 2. Exact 1-based item_no match (or numeric id like "1")
    for b in briefs_list:
        if not isinstance(b, dict):
            continue
        bno = b.get("item_no")
        if bno is not None and str(bno).strip().isdigit() and int(str(bno).strip()) == item_no:
            return b
        bid_str = str(b.get("id") or "").strip()
        if bid_str.isdigit() and int(bid_str) == item_no:
            return b

    # 3. Positional fallback when Gemini returned the exact same number of briefs in order
    if len(briefs_list) == total_items and 0 <= raw_idx < len(briefs_list) and isinstance(briefs_list[raw_idx], dict):
        return briefs_list[raw_idx]

    # 4. Entity name fallback inside heading/short_headline/summary
    if len(ent_norm) >= 4:
        for b in briefs_list:
            if not isinstance(b, dict):
                continue
            b_blob = re.sub(r"[^a-z0-9]+", "", f"{b.get('heading', '')} {b.get('short_headline', '')} {b.get('summary', '')}".lower())
            if ent_norm[:10] in b_blob:
                return b
    return {}


def _is_brief_in_target_lang(b: dict, lang_code: str) -> bool:
    if not isinstance(b, dict):
        return False
    heading = str(b.get("heading") or "").strip()
    summary = str(b.get("summary") or "").strip()
    if len(heading) < 8 or len(summary) < 25:
        return False
    if RAW_FILING_DUMP_RE.search(summary) or RAW_FILING_DUMP_RE.search(heading):
        return False
    if lang_code == "en":
        return True
    rng = SCRIPT_RANGES[lang_code]
    h_ind = len(re.findall(f"[{rng}]", heading))
    s_ind = len(re.findall(f"[{rng}]", summary))
    s_lat = len(re.findall(r"[A-Za-z]", summary))
    return (h_ind >= 4) and (s_ind >= 24) and ((s_ind / max(s_ind + s_lat, 1)) >= 0.40)


def validate_discover_and_human_quality(draft: dict, lang_code: str, items: list[dict]) -> list[str]:
    errs = []
    lname = LANG_UI[lang_code]["name"]
    title = str(draft.get("seo_title") or "").strip()
    meta = str(draft.get("meta_description") or "").strip()
    intro = str(draft.get("intro_paragraph") or "").strip()
    highlights = draft.get("key_highlights") or []
    briefs = draft.get("news_briefs") or []
    faqs = draft.get("faqs") or []

    max_t = 82 if lang_code == "en" else 98
    if len(title) < 34 or len(title) > max_t:
        errs.append(f"seo_title length ({len(title)}) must be 38-{max_t} chars for Discover/News CTR.")
    if ROBOTIC_TITLE_RE.search(title) or WEAK_BORING_TITLE_RE.search(title):
        errs.append(f"seo_title sounds boring/robotic ('{title[:65]}'). Rewrite like a punchy front-page newspaper editor leading with today's #1 company/SEBI event + active verb + concrete number (NEVER use 'Stock Updates', 'Daily Market News', 'Overhaul', 'Rules Updated').")
    lead_it, _ = rank_best_news_for_seo(items)
    if lead_it and lead_it.get("entity"):
        lead_tok = re.sub(r"[^a-z0-9]", "", str(lead_it["entity"]).split()[0].lower())
        if len(lead_tok) >= 3 and lead_tok not in ("govt", "india") and lead_tok not in title.lower():
            errs.append(f"seo_title MUST lead with today's #1 biggest story '{lead_it['entity']}' right at the start for maximum Google News/Discover CTR!")
    if len(meta) < 95 or len(meta) > 156:
        errs.append(f"meta_description length ({len(meta)}) must be a complete 100-152 char sentence.")
    if ROBOTIC_META_RE.search(meta):
        errs.append("meta_description sounds AI/bot-written. State 1-2 concrete verified facts/numbers directly like a newsroom standfirst — avoid 'detailed', 'comprehensive', 'various', 'in this article'.")
    elif lang_code == "en":
        lw = re.sub(r"[^a-z]", "", meta.split()[-1].lower()) if meta.split() else ""
        if lw in DANGLING_META_ENDINGS:
            errs.append(f"meta_description ends abruptly on '{lw}'. Rewrite as a complete sentence.")

    if len(intro) < 45:
        errs.append("intro_paragraph is too short.")
    if len(highlights) < min(3, len(items)):
        errs.append("key_highlights must contain 3-4 crisp 1-line takeaways.")
    if len(briefs) < len(items):
        errs.append(f"news_briefs has {len(briefs)} items, expected {len(items)}. Return ALL {len(items)} items with exact `item_no` and `id`.")
    if len(faqs) < 3:
        errs.append("Must include 3 concise factual FAQs.")

    missing_or_wrong_lang = []
    too_short_cards = []
    starts = []
    start_counts = {}
    for raw_idx, it in enumerate(items):
        b = resolve_brief_for_item(it, raw_idx, briefs, len(items))
        if not _is_brief_in_target_lang(b, lang_code):
            missing_or_wrong_lang.append(f"#{raw_idx+1} {it.get('entity')} ({it.get('id')})")
            continue
        sum_txt = str(b.get("summary") or "").strip()
        w = sum_txt.split()
        min_w = MIN_CARD_WORDS if len(str(it.get("raw_summary") or "")) >= 200 else 42
        if len(w) < min_w:
            too_short_cards.append(f"#{raw_idx+1} {it.get('entity')} ({len(w)} words)")
        if len(w) >= 2:
            st = " ".join(w[:2]).lower()
            starts.append(st)
            if len(st) >= 4:
                start_counts[st] = start_counts.get(st, 0) + 1
        raw_kps_v = [str(x).strip() for x in (b.get("key_points") or []) if str(x).strip()]
        if _is_multi_decision_regulatory_item(it):
            bad_kps_v = [kp[:55] for kp in raw_kps_v if not _is_kp_in_target_lang(kp, lang_code)]
            if bad_kps_v:
                errs.append(
                    f"Regulatory item '{it.get('entity')}' ({it.get('id')}) has English or legal-jargon `key_points`: {bad_kps_v[:2]}. "
                    f"Write EVERY `key_points` bullet 100% in plain natural {lname} — ZERO Regulation 30 / Schedule III legalese!"
                )
            elif len(str(it.get("raw_summary") or "")) >= 280 and len(raw_kps_v) < 2 and len(sum_txt) < 260:
                errs.append(f"Regulatory item '{it.get('entity')}' ({it.get('id')}) is too vague. Include 2-4 plain {lname} factual `key_points` from `raw_summary`.")
        elif raw_kps_v:
            # Strip any unwanted bot-like key_points from normal company cards immediately
            b["key_points"] = []

    if too_short_cards:
        errs.append(
            f"{len(too_short_cards)} card(s) are too thin for SEO/Discover ranking: {too_short_cards[:4]}. "
            f"Expand EACH card's `summary` to ~90-110 words (2 crisp reporter-style paragraphs separated by `\n\n`) clearly explaining what the PDF/filing says and what it means for investors!"
        )

    generic_faq_re = re.compile(
        r"(આ\s+માહિતી\s+ક્યાંથી|સત્તાવાર\s+સ્ત્રોત\s+કયા|यह\s+जानकारी\s+कहाँ\s+से|आधिकारिक\s+स्रोत\s+क्या|"
        r"official\s+sources?\s+for\s+today|where\s+(?:are|is)\s+these\s+updates\s+sourced)",
        flags=re.I,
    )
    bad_faqs = [str(f.get("q") or "")[:60] for f in faqs if isinstance(f, dict) and generic_faq_re.search(str(f.get("q") or ""))]
    if bad_faqs:
        errs.append(f"Generic/bot FAQ detected: {bad_faqs[:2]}. Replace with real investor search questions naming today's specific companies or SEBI/RBI updates!")

    if missing_or_wrong_lang:
        errs.append(
            f"{len(missing_or_wrong_lang)} card(s) missing, mismatched `id`, or still in English/raw filing text: {missing_or_wrong_lang[:5]}. "
            f"Write EVERY SINGLE card's `heading`, `short_headline`, and `summary` in simple, plain {lname} with exact `item_no` and `id`!"
        )

    for i in range(len(starts) - 1):
        if starts[i] and starts[i] == starts[i + 1] and len(starts[i]) >= 4:
            errs.append(f"Robotic repetition: consecutive cards start identically with '{starts[i]}'. Vary openings naturally.")
            break
    for st, cnt in start_counts.items():
        if cnt >= 3:
            errs.append(f"Repetitive opening phrase '{st}' used {cnt} times across cards. Rewrite with varied natural journalism openings.")
            break

    blob = " ".join(
        [title, meta, intro]
        + [str(h) for h in highlights]
        + [
            f"{b.get('heading','')} {b.get('short_headline','')} {b.get('summary','')} " + " ".join(str(kp) for kp in (b.get("key_points") or []))
            for b in briefs if isinstance(b, dict)
        ]
        + [f"{f.get('q','')} {f.get('a','')}" for f in faqs if isinstance(f, dict)]
    )
    if blob.count("—") > 2:
        errs.append("Too many em-dashes ('—'). Keep at most 1.")
    if ARABIC_URDU_RE.search(blob) or UNSUPPORTED_SCRIPT_RE.search(blob):
        errs.append(f"Foreign/unsupported script detected in {lname}.")
    if lang_code != "en":
        for other_c, rng in SCRIPT_RANGES.items():
            if other_c != lang_code and re.search(f"[{rng}]", blob):
                errs.append(f"Cross-script leak from '{other_c}' in {lname}.")
        mixed_hits = MIXED_SCRIPT_WORD_RE.findall(blob)
        if mixed_hits:
            errs.append(f"Corrupted mixed-script word(s) detected: {mixed_hits[:4]}. NEVER mix Latin and {lname} letters inside one word; use simple natural {lname} words.")
        indic_cnt = len(re.findall(f"[{SCRIPT_RANGES[lang_code]}]", blob))
        latin_cnt = len(re.findall(r"[A-Za-z]", blob))
        if indic_cnt < 260 or (indic_cnt / max(indic_cnt + latin_cnt, 1)) < 0.48:
            errs.append(f"Too much English in {lname} article (only {indic_cnt} {lname} chars vs {latin_cnt} English chars). Rewrite 100% naturally in {lname} script — keep ONLY company names & NSE/BSE/SEBI/RBI/IPO acronyms in English.")

    m_ai = STRICT_ZERO_AI_BOT_RE.search(blob)
    if m_ai:
        errs.append(f"Forbidden AI/Bot word '{m_ai.group(0)}' detected — remove completely!")
    hits = [p for p in BANNED_AI_AND_SEBI_PHRASES if p in blob.lower()]
    if hits:
        errs.append(f"Banned AI/SEBI phrases found: {hits[:5]}")
    if lang_code == "hi":
        if re.search(r"\d\s+Cr\b", blob):
            errs.append("Use 'करोड़' instead of English 'Cr' in Hindi prose.")
        if re.search(r"\b\d+\s*(?:months?|years?|days?)\b", blob, flags=re.I):
            errs.append("Use 'महीने/साल/दिन' instead of English timeline units in Hindi prose.")
    return errs


def generate_market_digest_lang(items: list[dict], lang_code: str, date_display: str, trending_kws: list[str], en_title_ref: str = "") -> dict:
    lname = LANG_UI[lang_code]["name"]
    short_date_display = re.sub(r"\s+20\d{2}$", "", str(date_display or "").strip())
    lead_story, ranked_stories = rank_best_news_for_seo(items)
    lead_title_hint = (
        f"#1 BIGGEST STORY TO LEAD THE HEADLINE & URL SLUG: {lead_story['entity']} ({lead_story['category']}) — {lead_story['raw_title']}"
        if lead_story else ""
    )
    compact = [
        {
            "item_no": idx_i,
            "id": it["id"],
            "entity": it["entity"],
            "category": it["category"],
            "prelim_sentiment": it.get("sentiment", "positive"),
            "cap_label": it["cap_label"],
            "source": it["source"],
            "raw_title": it["raw_title"],
            "raw_summary": str(it["raw_summary"] or "")[:4000],
        }
        for idx_i, it in enumerate(items, 1)
    ]
    voice_map = {
        "gu": "દિવ્ય ભાસ્કર / ગુજરાત સમાચારના અનુભવી બિઝનેસ રિપોર્ટરની જેમ એકદમ કુદરતી, સીધી અને જીવંત ગુજરાતીમાં લખો. અંગ્રેજીમાંથી સીધું ભાષાંતર કે પુસ્તકિયા શબ્દો (જેમ કે 'નિયમનકારી સંસ્થા દ્વારા', 'અનુસંધાને', 'પ્રક્રિયા પૂર્ણ થઈ') બિલકુલ ન વાપરો. રોજિંદા શેરબજારના વાચકોને તરત સમજાય તેવા સીધા વાક્યો અને આંકડા/મુદ્દા લખો.",
        "hi": f"दैनिक भास्कर / Moneycontrol हिन्दी के अनुभवी बिजनेस रिपोर्टर जैसी सहज, बोलचाल की सीधी हिन्दी में लिखें। अंग्रेजी हेडलाइन ({en_title_ref}) का शाब्दिक अनुवाद न करें — हिन्दी पाठकों के लिए बिल्कुल अलग, असरदार हेडलाइन और स्वाभाविक शैली में लिखें। किताबी शब्द या AI/बॉट जैसा लहजा बिल्कुल न रखें।",
        "ta": "Write like a seasoned Dinamalar / Hindu Tamil business reporter — crisp, conversational contemporary Tamil, never stiff literal translation. Lead with concrete numbers, decisions, and plain facts.",
        "te": "Write like a seasoned Eenadu / Sakshi business reporter — natural, crisp contemporary Telugu, never stiff literal translation. Lead with concrete numbers, decisions, and plain facts.",
        "en": "Write like a veteran Mint / Economic Times Mumbai desk reporter — plain, sharp, active-voice Indian business English. Zero pompous AI words ('culminated', 'market watchdog', 'unveiled', 'underscores', 'pursuant to'). Lead directly with exact numbers, dates, and concrete decisions.",
    }

    prompt = f"""
You are Sachin Patel, financial editor of Market Munafa, writing today's consolidated Indian Stock Market News brief for {date_display} in {lname}.

{GOOGLE_DISCOVER_HUMAN_MANDATE}

LANGUAGE & VOICE INSTRUCTION:
{voice_map[lang_code]}

LIVE GOOGLE INDIA TRENDING / INVESTOR SEARCH QUERIES TO SOLVE NATURALLY (NO STUFFING):
{", ".join(trending_kws)}

{lead_title_hint}

VERIFIED OFFICIAL UPDATES FOR TODAY ({len(items)} ITEMS FROM NSE, BSE, SEBI, RBI & PIB):
{json.dumps(compact, ensure_ascii=False, indent=2)}

REQUIREMENTS:
1. `seo_title`: Write a **PUNCHY, HIGH-CTR FRONT-PAGE NEWSPAPER HEADLINE** in {lname} (44-76 chars EN / 42-88 chars Indic) that makes an Indian investor instantly want to click!
   - Put today's **#1 BIGGEST STORY** (exact company/SEBI name + concrete action verb + exact ₹ figure/ratio/decision) RIGHT AT THE START, followed by 1-2 other top updates + short date `({short_date_display})` (NO year like 2026!).
   - Examples of GREAT punchy headlines:
     * EN: "Tata Steel Gets NCLT Nod for NINL Merger; Mankind Q3 Date & RBI Update ({short_date_display})"
     * EN: "SEBI Cuts SME IPO Min Bid to ₹1 Lakh; Tata Steel Merger & New Listings ({short_date_display})"
     * GU: "Tata Steel ના NINL મર્જરને NCLT ની લીલી ઝંડી, Mankind રિઝલ્ટ ડેટ અને મોટા અપડેટ્સ ({short_date_display})"
     * GU: "SEBI એ SME IPO ની લિમિટ ₹1 લાખ કરી, Tata Steel મર્જર અને આજના મોટા સમાચાર ({short_date_display})"
     * HI: "Tata Steel को NINL मर्जर पर NCLT की हरी झंडी, Mankind रिजल्ट डेट और बड़े अपडेट्स ({short_date_display})"
   - STRICTLY BANNED boring/robotic titles: NEVER write generic titles like "Stock Updates", "Daily Market News", "Market Round-Up", "આજના શેરબજાર સમાચાર", or a dry comma-list of companies without stating the concrete event!
1B. `url_slug`: (English lowercase hyphenated slug, 3-6 high-intent keywords anchored to today's #1 BIGGEST STORY — NO date/year/filler words like 'today'/'news'/'updates', e.g. `tata-steel-ninl-merger-mankind-pharma` or `sebi-sme-ipo-1-lakh-tata-steel-merger`).
2. `meta_description`: ONE crisp, natural newsroom summary sentence (110-148 chars) in {lname} naturally weaving the focus keyword ("Today Share News" / "आज के शेयर समाचार") with 2-3 real companies/regulators and exact figures — ZERO robotic filler.
3. `intro_paragraph`: Crisp 3-4 sentence (~65-85 words) human newsroom lead starting straight with the #1 headline development and setting clear context for today's top market triggers.
4. `key_highlights`: 3 to 4 crisp 1-line bullet takeaways covering the biggest updates today (helps mobile/Discover readers scan fast).
5. `news_briefs`: EXACTLY {len(items)} items in the EXACT SAME order (`item_no` 1 to {len(items)}), copying each `item_no` and `id` verbatim from input:
   - `item_no`: exact integer `item_no` from input (1, 2, 3...)
   - `id`: exact `id` string from input (copy character-for-character!)
   - `sentiment`: strictly `"positive"` (approvals, IPO/new launches, dividend/buyback/bonus, M&A/expansion, cap upgrade, trade deals, constructive policy) OR `"negative"` (SEBI/tax/GST penalties or notices, rating downgrade, plant/USFDA issues, adverse court/NCLT orders, cautionary curbs). Keep strictly factual — NO buy/sell tips.
   - `cat_disp`: Natural {lname} label for the category
   - `short_headline`: Crisp 5-9 word plain {lname} headline for the summary table (NEVER copy raw BSE/NSE titles like "Announcement under Regulation 30" or scrip codes!)
   - `heading`: Clean, natural {lname} newspaper heading stating the company/authority name and what happened. Write like a real human reporter — no artificial gimmicks.
   - `summary`: **AROUND 90 TO 110 WORDS (~100 words)** written like a real human financial reporter in **2 clean short paragraphs separated by `\n\n`**:
     * Paragraph 1 (~45-55 words): Clearly report the core news from the PDF/filing — who announced what, exact ₹ amount, dates, ratios, board/regulator decisions, and key facts.
     * Paragraph 2 (~45-55 words): Plain-language human explanation — explain to an ordinary retail investor what this actually means for the company, its business operations, or shareholders (simplify any financial/regulatory jargon naturally; ZERO buy/sell calls, ZERO target prices, ZERO raw filing headers like CIN, Regd. Office, Regulation 30, Dear Sir/Madam, or XBRL!).
   - `key_points`: MUST BE `[]` (empty array) for ALL company stock announcements (BSE/NSE corporate filings)! Include 2-4 short, plain-language {lname} bullets ONLY for multi-decision SEBI/RBI/PIB policy/board releases — NEVER dump English text, NEVER write "Regulation 30", "Schedule III", "Listing Obligations", or "Observation Letters"!
   - AVOID generic AI corporate endings like "ઓપરેશનલ કાર્યક્ષમતામાં સુધારો થશે, જે લાંબા ગાળાના વિકાસ માટે મહત્વપૂર્ણ પગલું છે" or "important step for long-term growth". Instead, state only concrete next steps or factual details actually present in the filing!
6. `faqs`: 3 to 4 real investor search FAQs in {lname} naming TODAY'S SPECIFIC COMPANIES or SEBI/RBI updates (e.g., "<Company Name> ના મર્જર/ડિવિડન્ડ/બોનસ અંગે શું જાહેરાત થઈ છે?" — NEVER write generic bot questions like "આ માહિતી ક્યાંથી લેવામાં આવી છે?" or "What are the official sources?").
7. MANDATORY {lname} LANGUAGE RULE: Write EVERY SINGLE `seo_title`, `meta_description`, `intro_paragraph`, `key_highlights`, `cat_disp`, `short_headline`, `heading`, `summary`, `key_points`, and `faqs` in natural {lname} script! Keep ONLY official company names, 0-9 digits, and NSE/BSE/SEBI/RBI/PIB/IPO acronyms in English.

Return ONLY valid JSON:
{{
  "seo_title": "...",
  "url_slug": "lead-company-main-event-second-company",
  "meta_description": "...",
  "intro_paragraph": "...",
  "key_highlights": ["...", "...", "..."],
  "news_briefs": [
    {{
      "item_no": 1,
      "id": "exact_id_from_input",
      "sentiment": "positive or negative",
      "cat_disp": "...",
      "short_headline": "...",
      "heading": "...",
      "summary": "...",
      "key_points": []
    }}
  ],
  "faqs": [
    {{"q": "...", "a": "..."}},
    {{"q": "...", "a": "..."}},
    {{"q": "...", "a": "..."}}
  ]
}}
"""
    draft = clean_human_text(call_gemini_json(prompt, temperature=0.40, label=f"NEWS-{lang_code.upper()}"))
    for rnd in range(1, MAX_FIX_ROUNDS + 1):
        if draft.get("meta_description"):
            draft["meta_description"] = clean_meta_description(draft["meta_description"], max_len=150, lang_code=lang_code)
        errs = validate_discover_and_human_quality(draft, lang_code, items)
        if not errs:
            return draft
        print(f"   🔧 [{lang_code.upper()}] Humanizer & SEO polish round {rnd}/{MAX_FIX_ROUNDS}: {errs[:2]}")
        err_lines = "\n- ".join(errs)
        source_ref_json = json.dumps(
            [{"id": c["id"], "entity": c["entity"], "raw_summary": c["raw_summary"][:900]} for c in compact],
            ensure_ascii=False,
        )
        fix_prompt = f"""
You are the Chief Editor of Market Munafa. Fix EVERY issue below in this {lname} JSON so it reads 100% HUMAN-WRITTEN and passes Google Discover & Google News quality checks.
Preserve all exact `id` values, verified numbers, and factual `key_points` from the source updates (do NOT invent facts).

ISSUES TO FIX:
- {err_lines}

SOURCE FACTS REFERENCE:
{source_ref_json}

CURRENT JSON:
{json.dumps(draft, ensure_ascii=False)}

Return ONLY the fixed valid JSON.
"""
        try:
            fixed_draft = clean_human_text(call_gemini_json(fix_prompt, temperature=0.22, label=f"FIX-{lang_code.upper()}"))
            if isinstance(fixed_draft, dict) and fixed_draft.get("news_briefs"):
                draft = fixed_draft
        except Exception as fix_exc:
            print(f"   ⚠️ [{lang_code.upper()}] Polish round {rnd} skipped safely: {fix_exc}")
            break
    if draft.get("meta_description"):
        draft["meta_description"] = clean_meta_description(draft["meta_description"], max_len=150, lang_code=lang_code)

    # HARD PER-CARD LANGUAGE & ID RESCUE GATE:
    # Guarantees ZERO raw English PDF dumps ever appear on Gujarati/Hindi/Tamil/Telugu (or English) pages!
    cur_briefs = draft.get("news_briefs") or []
    fixed_map = {}
    bad_items = []
    for raw_idx, it in enumerate(items):
        matched_b = resolve_brief_for_item(it, raw_idx, cur_briefs, len(items))
        if _is_brief_in_target_lang(matched_b, lang_code):
            clean_b = dict(matched_b)
            clean_b["item_no"] = raw_idx + 1
            clean_b["id"] = it["id"]
            fixed_map[it["id"]] = clean_b
        else:
            bad_items.append({
                "item_no": raw_idx + 1,
                "id": it["id"],
                "entity": it["entity"],
                "category": it["category"],
                "prelim_sentiment": it.get("sentiment", "positive"),
                "raw_title": it["raw_title"],
                "raw_summary": str(it["raw_summary"] or "")[:1800],
            })

    if bad_items:
        print(f"   🚨 [{lang_code.upper()}] Rescuing {len(bad_items)} missing/English card(s) into pure {lname}...")
        rescue_prompt = f"""
You are a senior {lname} business journalist. Write plain, simple, 100% human-sounding {lname} news summaries for ONLY these {len(bad_items)} items.
STRICT RULES:
1. EVERY `cat_disp`, `short_headline`, `heading`, and `summary` MUST be written in natural everyday {lname} script — ZERO English sentences! Keep only company names, 0-9 digits, and NSE/BSE/SEBI/RBI/IPO acronyms in English.
2. Write ~90-105 words per card in 2 simple reporter-style paragraphs separated by `\n\n` — Paragraph 1 stating the concrete PDF/filing facts (dates, ₹ amounts, ratios), Paragraph 2 explaining plainly what this means for ordinary investors (NEVER copy CIN, office addresses, Regulation 30, Dear Sir/Madam, or XBRL).
3. Copy each `item_no` and `id` verbatim from the input.

ITEMS:
{json.dumps(bad_items, ensure_ascii=False, indent=2)}

Return ONLY valid JSON:
{{
  "news_briefs": [
    {{
      "item_no": 1,
      "id": "exact_id",
      "sentiment": "positive or negative",
      "cat_disp": "...",
      "short_headline": "...",
      "heading": "...",
      "summary": "...",
      "key_points": []
    }}
  ]
}}
"""
        try:
            rescued_obj = clean_human_text(call_gemini_json(rescue_prompt, temperature=0.20, label=f"RESCUE-{lang_code.upper()}"))
            rescued_list = rescued_obj.get("news_briefs") or [] if isinstance(rescued_obj, dict) else []
            for r_i, bi in enumerate(bad_items):
                rb = resolve_brief_for_item(bi, r_i, rescued_list, len(bad_items))
                if _is_brief_in_target_lang(rb, lang_code):
                    rb_c = dict(rb)
                    rb_c["item_no"] = bi["item_no"]
                    rb_c["id"] = bi["id"]
                    fixed_map[bi["id"]] = rb_c
        except Exception as rexc:
            print(f"   ⚠️ [{lang_code.upper()}] Card rescue warning: {rexc}")

    sanitized_briefs = []
    for it in items:
        if it["id"] in fixed_map:
            cb = dict(fixed_map[it["id"]])
            cb["key_points"] = clean_and_filter_key_points(cb.get("key_points"), lang_code, it)
            sanitized_briefs.append(cb)
    draft["news_briefs"] = sanitized_briefs
    return draft


# ==============================================================================
# 9. GOOGLE DISCOVER + NEWS + SEARCH OPTIMIZED HTML BUILDER
# ==============================================================================

# ================= PROTECTED GOOGLE TRANSLATE SWITCHER (EN + HI NATIVE, NUMBERS & COMPANIES LOCKED) =================
MM_GT_QUICK_LANGS = [
    ("gu", "ગુજરાતી"),
    ("mr", "मराठी"),
    ("bn", "বাংলা"),
    ("ta", "தமிழ்"),
    ("te", "తెలుగు"),
    ("kn", "ಕನ್ನಡ"),
    ("ml", "മലയാളം"),
    ("ur", "اردو"),
]

MM_GT_MORE_LANGS = [
    ("pa", "ਪੰਜਾਬੀ (Punjabi)"),
    ("or", "ଓଡ଼ିଆ (Odia)"),
    ("as", "অসমীয়া (Assamese)"),
    ("ne", "नेपाली (Nepali)"),
    ("gom", "कोंकणी (Konkani)"),
    ("mai", "मैथिली (Maithili)"),
    ("doi", "डोगरी (Dogri)"),
    ("sa", "संस्कृतम् (Sanskrit)"),
    ("sd", "सिंधी (Sindhi)"),
    ("bho", "भोजपुरी (Bhojpuri)"),
    ("mni-Mtei", "Manipuri (Meiteilon)"),
    ("lus", "Mizo"),
    ("ar", "العربية (Arabic)"),
    ("es", "Español (Spanish)"),
    ("fr", "Français (French)"),
    ("de", "Deutsch (German)"),
    ("ja", "日本語 (Japanese)"),
    ("zh-CN", "中文 (Chinese)"),
    ("ko", "한국어 (Korean)"),
    ("ru", "Русский (Russian)"),
    ("pt", "Português (Portuguese)"),
    ("id", "Bahasa Indonesia"),
    ("tr", "Türkçe (Turkish)"),
    ("th", "ไทย (Thai)"),
    ("vi", "Tiếng Việt (Vietnamese)"),
    ("sw", "Kiswahili (Swahili)"),
]

MM_GT_ALL_CODES = ",".join([c for c, _ in MM_GT_QUICK_LANGS + MM_GT_MORE_LANGS])

MM_GT_SCRIPT_TEMPLATE = r"""<script>
(function(){
  var SRC_LANG = __MM_SRC_LANG__;
  var ART_ID = __MM_ART_ID__;
  var LOCKED_ENTITIES = __MM_LOCKED_ENTS__;
  var INC_LANGS = __MM_INC_LANGS__;
  window.__MM_LOCKED_ENTITIES__ = (window.__MM_LOCKED_ENTITIES__ || []).concat(LOCKED_ENTITIES || []);
  if(window.__MM_GT_ENGINE_INIT__) return;
  window.__MM_GT_ENGINE_INIT__ = true;

  var protectedDone = false;
  var gtScriptLoaded = false;
  var pendingTarget = "";

  function escRe(s){ return s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&"); }

  function mmProtectFinancialData(){
    if(protectedDone) return;
    protectedDone = true;
    var roots = [];
    var art = document.getElementById(ART_ID) || document.querySelector("article.mm-digest-art, article.mm-pulse-art, article.mm-news-art, article.mm-sa-art, article.mm-results-art, article");
    if(art) roots.push(art);
    var h1 = document.querySelector("main h1, .article-h1, .post-title, h1");
    if(h1 && (!art || !art.contains(h1))) roots.push(h1);
    document.querySelectorAll(".ticker, .ticker-bar, .market-ticker, [class*='ticker'], header, .edition-bar, .section-strip, nav, svg, time, code").forEach(function(el){
      el.classList.add("notranslate");
      el.setAttribute("translate", "no");
    });
    if(art){
      art.querySelectorAll(".mm-tbl-link, .mm-num, .mm-co-name, svg, time").forEach(function(el){
        el.classList.add("notranslate");
        el.setAttribute("translate", "no");
      });
      art.querySelectorAll("td, th, .mm-meta-val").forEach(function(el){
        var t = (el.textContent || "").trim();
        if(!t) return;
        if(/^[₹Rs\.INRUSD$€£\d,\.+\-%x\s\/()|CrLakhsBnMnFYQHM:–—-]+$/i.test(t)){
          el.classList.add("notranslate");
          el.setAttribute("translate", "no");
        }
      });
    }

    var entsAll = [];
    var seenEnt = {};
    (window.__MM_LOCKED_ENTITIES__ || LOCKED_ENTITIES || []).forEach(function(e){
      var s = String(e || "").trim();
      var k = s.toLowerCase();
      if(s.length >= 3 && !seenEnt[k]){ seenEnt[k] = 1; entsAll.push(s); }
    });
    entsAll.sort(function(a, b){ return b.length - a.length; });

    var parts = [];
    if(entsAll.length){
      var entAlts = entsAll.map(escRe).filter(Boolean);
      if(entAlts.length) parts.push("(?:" + entAlts.join("|") + ")");
    }
    parts.push("\\b[A-Z][A-Za-z0-9&.\\-]*(?:\\s+[A-Z][A-Za-z0-9&.\\-]*){0,4}\\s+(?:Limited|Ltd\\.?|Private\\s+Limited|Pvt\\.?\\s*Ltd\\.?|Industries|Infra|Infrastructure|Projects|Bank|Motors|Pharma|Pharmaceuticals|Power|Energy|Steel|Technologies|Solutions|Engineering|Holdings|Capital|Finance|Enterprises|Corp\\.?|Corporation|Systems|Logistics|Chemicals|Realty|Securities|Metals|Foods|Healthcare|Buildcon|Defence)\\b");
    parts.push("(?:₹|Rs\\.?|INR|USD|\\$|EUR|€|GBP|£)\\s*[+-]?\\d[\\d,]*(?:\\.\\d+)?(?:\\s*(?:Cr\\.?|Crores?|Lakhs?|Lacs?|Bn|Mn|Billion|Million|K))?");
    parts.push("\\b\\d{1,2}\\s+(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*\\s+20\\d{2}\\b");
    parts.push("[+-]?\\d[\\d,]*(?:\\.\\d+)?(?:\\s*(?:%|x\\b|bps\\b|kW\\b|MW\\b|GW\\b|MT\\b|km\\b|Cr\\.?\\b))?");
    parts.push("\\b(?:Market\\s+Munafa|NSE\\s+Emerge|BSE\\s+SME|S&P\\s*500|Dow\\s+Jones|Russell\\s+2000|Nifty\\s*50|Bank\\s+Nifty|GIFT\\s+Nifty|NSE|BSE|SEBI|RBI|NPCI|UPI|IMPS|NEFT|RTGS|IPO|SME|DRHP|UDRHP|RHP|GMP|QIB|NII|sNII|bNII|RII|HNI|FII|FPI|DII|MCap|CMP|LTP|P\\/E|P\\/B|PE|ROE|ROCE|RoNW|EPS|NAV|EBITDA|PAT|PBT|NPA|GNPA|NNPA|PCR|CASA|MCLR|EBLR|RLLR|Repo|CRR|SLR|GDP|CPI|WPI|FOMC|Fed|USTR|WTO|PIB|MoD|DRDO|DAC|FTA|CEPA|GST|Nasdaq|Sensex|VIX|DXY|MCX|COMEX|Brent|WTI|EPC|JV|O&M|LoA|LoI|NoA|PSU|FY\\d{2,4}|Q[1-4]|H[12]|9M|6M|3M|YoY|QoQ|T\\+[1-3]|ASBA|PAN|ISIN|CIN|INR|USD|EUR|IST)\\b");

    var masterRe = new RegExp("(" + parts.join("|") + ")", "g");
    var skipTags = { SCRIPT:1, STYLE:1, SVG:1, SELECT:1, OPTION:1, NAV:1, CODE:1, PRE:1, TEXTAREA:1 };

    roots.forEach(function(root){
      var walker = document.createTreeWalker(root, NodeFilter.SHOW_TEXT, {
        acceptNode: function(node){
          if(!node.nodeValue || !node.nodeValue.trim()) return NodeFilter.FILTER_REJECT;
          var p = node.parentElement;
          while(p){
            if(skipTags[p.tagName]) return NodeFilter.FILTER_REJECT;
            if(p.classList && p.classList.contains("notranslate")) return NodeFilter.FILTER_REJECT;
            if(p.getAttribute && p.getAttribute("translate") === "no") return NodeFilter.FILTER_REJECT;
            p = p.parentElement;
          }
          return NodeFilter.FILTER_ACCEPT;
        }
      });
      var nodes = [];
      var cur;
      while((cur = walker.nextNode())) nodes.push(cur);
      nodes.forEach(function(tn){
        var txt = tn.nodeValue;
        masterRe.lastIndex = 0;
        if(!masterRe.test(txt)) return;
        masterRe.lastIndex = 0;
        var frag = document.createDocumentFragment();
        var lastIdx = 0;
        var m;
        while((m = masterRe.exec(txt)) !== null){
          if(m[0].length === 0){ masterRe.lastIndex++; continue; }
          if(m.index > lastIdx) frag.appendChild(document.createTextNode(txt.slice(lastIdx, m.index)));
          var sp = document.createElement("span");
          sp.className = "notranslate";
          sp.setAttribute("translate", "no");
          sp.textContent = m[0];
          frag.appendChild(sp);
          lastIdx = masterRe.lastIndex;
        }
        if(lastIdx < txt.length) frag.appendChild(document.createTextNode(txt.slice(lastIdx)));
        if(tn.parentNode) tn.parentNode.replaceChild(frag, tn);
      });
    });
  }

  function setCookieAll(val){
    var exp = val ? "" : "; expires=Thu, 01 Jan 1970 00:00:00 GMT";
    document.cookie = "googtrans=" + val + exp + "; path=/";
    var h = location.hostname || "";
    if(h && h.indexOf(".") !== -1){
      document.cookie = "googtrans=" + val + exp + "; path=/; domain=" + h;
      var parts = h.split(".");
      if(parts.length >= 2){
        document.cookie = "googtrans=" + val + exp + "; path=/; domain=." + parts.slice(-2).join(".");
      }
    }
  }

  function getGtCookieLang(){
    var m = document.cookie.match(/(?:^|;\s*)googtrans=\/[^\/]+\/([^;\s]+)/);
    return m ? decodeURIComponent(m[1]) : "";
  }

  function updateActiveUi(lang){
    document.querySelectorAll(".mm-langbar .mm-gt-btn").forEach(function(el){
      el.classList.toggle("mm-gt-active", el.getAttribute("data-mm-lang") === lang);
    });
    document.querySelectorAll(".mm-gt-select, #mm-top-gt-select").forEach(function(sel){
      var foundOpt = Array.prototype.some.call(sel.options, function(o){ return o.value === lang; });
      sel.value = foundOpt ? lang : "";
    });
    var st = document.getElementById("mm-gt-status");
    var stTxt = document.getElementById("mm-gt-status-txt");
    if(st && stTxt){
      if(lang && lang !== SRC_LANG){
        stTxt.textContent = "Google Translate (" + lang.toUpperCase() + ") • Numbers & Company Names Locked in English";
        st.style.display = "block";
      } else {
        st.style.display = "none";
      }
    }
  }

  function applyCombo(targetLang, tries){
    var combo = document.querySelector("#mm_gt_host select.goog-te-combo, select.goog-te-combo");
    if(combo){
      combo.value = targetLang;
      combo.dispatchEvent(new Event("change", { bubbles: true }));
      updateActiveUi(targetLang);
      return;
    }
    if(tries > 0){
      setTimeout(function(){ applyCombo(targetLang, tries - 1); }, 250);
    }
  }

  window.mmGtInit = function(){
    if(window.google && google.translate && google.translate.TranslateElement){
      var host = document.getElementById("mm_gt_host");
      if(!host){
        host = document.createElement("div");
        host.id = "mm_gt_host";
        host.className = "notranslate";
        host.setAttribute("translate", "no");
        host.style.cssText = "display:none !important;position:absolute;left:-9999px;";
        document.body.appendChild(host);
      }
      new google.translate.TranslateElement({
        pageLanguage: SRC_LANG,
        includedLanguages: INC_LANGS,
        autoDisplay: false
      }, "mm_gt_host");
      if(pendingTarget){
        var t = pendingTarget;
        pendingTarget = "";
        applyCombo(t, 28);
      }
    }
  };

  function loadGtScript(){
    if(gtScriptLoaded) return;
    gtScriptLoaded = true;
    var s = document.createElement("script");
    s.src = "https://translate.google.com/translate_a/element.js?cb=mmGtInit";
    s.async = true;
    document.head.appendChild(s);
  }

  window.mmClearGtCookie = function(){
    setCookieAll("");
  };

  window.mmResetOriginalLang = function(){
    setCookieAll("");
    updateActiveUi(SRC_LANG);
    var combo = document.querySelector("#mm_gt_host select.goog-te-combo, select.goog-te-combo");
    if(combo){
      combo.value = SRC_LANG;
      combo.dispatchEvent(new Event("change", { bubbles: true }));
    }
    if(document.documentElement.classList.contains("translated-ltr") || document.documentElement.classList.contains("translated-rtl")){
      location.reload();
    }
  };

  window.mmTranslateTo = function(targetLang){
    if(!targetLang || targetLang === SRC_LANG){
      window.mmResetOriginalLang();
      return;
    }
    mmProtectFinancialData();
    setCookieAll("/" + SRC_LANG + "/" + targetLang);
    updateActiveUi(targetLang);
    var combo = document.querySelector("#mm_gt_host select.goog-te-combo, select.goog-te-combo");
    if(combo){
      applyCombo(targetLang, 10);
    } else {
      pendingTarget = targetLang;
      loadGtScript();
    }
  };

  var existingLang = getGtCookieLang();
  if(existingLang && existingLang !== SRC_LANG){
    if(document.readyState === "loading"){
      document.addEventListener("DOMContentLoaded", function(){ window.mmTranslateTo(existingLang); });
    } else {
      window.mmTranslateTo(existingLang);
    }
  }
})();
</script>"""


def build_mm_translator_css_and_bar(
    article_dom_id,
    lang_code,
    active_langs,
    live_langs=None,
    locked_entities=None,
    pending_uid="",
    show_pending_fn="",
):
    """
    Generates:
      1. Clean CSS hiding Google Translate's top banner & tooltips, isolating RTL numbers, and styling dark mode.
      2. `<nav class="mm-langbar notranslate" translate="no">` with:
         - Real Native SEO links for English & हिन्दी
         - 1-Click instant Google Translate pills for ગુજરાતી, मराठी, বাংলা, தமிழ், తెలుగు, ಕನ್ನಡ, മലയാളം, اردو
         - Dropdown for ALL other Indian & global spoken languages
      3. Smart JS Engine (`mmProtectFinancialData` + lazy-loaded Google Translate) that locks ALL numbers,
         ₹ figures, percentages, dates, stock tickers/acronyms, and company names in English BEFORE translating!
    """
    live_set = set(live_langs or active_langs)
    native_btns = []
    for code in active_langs:
        lbl = LANG_UI[code]["btn"]
        if code == lang_code:
            native_btns.append(
                f'<button type="button" class="mm-gt-btn mm-gt-native mm-gt-active" data-mm-lang="{code}" '
                f'aria-current="page" onclick="mmResetOriginalLang()">{html.escape(lbl)}</button>'
            )
        elif code in live_set:
            native_btns.append(
                f'<a class="mm-gt-btn mm-gt-native" data-mm-lang="{code}" href="__MM_URL_{code.upper()}__" '
                f'hreflang="{LANG_UI[code]["in_lang"]}" onclick="mmClearGtCookie()">{html.escape(lbl)}</a>'
            )
        elif show_pending_fn:
            native_btns.append(
                f'<button type="button" class="mm-gt-btn" onclick="{show_pending_fn}(\'{code}\')">{html.escape(lbl)}</button>'
            )

    quick_btns = []
    for code, lbl in MM_GT_QUICK_LANGS:
        if code in active_langs:
            continue
        quick_btns.append(
            f'<button type="button" class="mm-gt-btn mm-gt-pill" data-mm-lang="{code}" '
            f'onclick="mmTranslateTo(\'{code}\')">{html.escape(lbl)}</button>'
        )

    more_opts = ['<option value="">🌐 अन्य भाषा / More Languages ▾</option>']
    for code, lbl in MM_GT_MORE_LANGS:
        if code in active_langs:
            continue
        more_opts.append(f'<option value="{code}">{html.escape(lbl)}</option>')
    more_select = (
        '<select class="mm-gt-select" aria-label="Select Language to Translate" '
        'onchange="if(this.value){mmTranslateTo(this.value);}">'
        + "".join(more_opts)
        + "</select>"
    )

    clean_ents = []
    seen_e = set()
    for ent in (locked_entities or []):
        es = " ".join(str(ent or "").split()).strip()
        if len(es) >= 3 and es.lower() not in seen_e:
            seen_e.add(es.lower())
            clean_ents.append(es)
    clean_ents.sort(key=len, reverse=True)
    ents_json = json.dumps(clean_ents[:60], ensure_ascii=False).replace("</", "<\\/")
    src_lang_js = json.dumps("hi" if lang_code == "hi" else "en")
    art_id_js = json.dumps(str(article_dom_id or ""))
    inc_langs_js = json.dumps(MM_GT_ALL_CODES)

    gt_css = """
  .goog-te-banner-frame, iframe.goog-te-banner-frame, .VIpgJd-ZVi9od-ORHb-OEVmcd, .skiptranslate > iframe { display:none !important; visibility:hidden !important; height:0 !important; }
  body { top:0 !important; position:static !important; }
  #goog-gt-tt, .goog-te-balloon-frame, .VIpgJd-ZVi9od-aZ2wEe-wOHMyf { display:none !important; }
  .goog-text-highlight { background:transparent !important; box-shadow:none !important; }
  span.notranslate { unicode-bidi:isolate; }
  .mm-langbar { display:flex; flex-direction:column; gap:8px; align-items:center; background:#f8fafc; padding:11px 12px; border-radius:10px; border:1px solid #e2e8f0; margin-bottom:18px; }
  .mm-langbar-row { display:flex; flex-wrap:wrap; gap:7px; justify-content:center; align-items:center; width:100%; }
  .mm-gt-btn { padding:7px 13px; border:1.5px solid #cbd5e1; border-radius:7px; background:#ffffff; color:#0f172a; font-weight:700; font-size:13.5px; text-decoration:none; cursor:pointer; line-height:1.25; font-family:inherit; display:inline-flex; align-items:center; transition:all 0.15s ease; }
  .mm-gt-btn:hover { border-color:#0f172a; }
  .mm-gt-btn.mm-gt-active { background:#0f172a !important; border-color:#0f172a !important; color:#ffffff !important; }
  .mm-gt-select { padding:7px 11px; border:1.5px solid #cbd5e1; border-radius:7px; background:#ffffff; color:#0f172a; font-weight:700; font-size:13px; cursor:pointer; max-width:230px; font-family:inherit; }
  .mm-gt-status { display:none; font-size:12px; color:#475569; text-align:center; line-height:1.45; }
  .mm-gt-status button { margin-left:8px; padding:2px 8px; border-radius:5px; border:1px solid #cbd5e1; background:#ffffff; color:#b91c1c; font-weight:700; font-size:11.5px; cursor:pointer; }
  body.dark-mode .mm-langbar { background:#161d28 !important; border-color:#253041 !important; }
  body.dark-mode .mm-gt-btn, body.dark-mode .mm-gt-select { background:#0f141c !important; color:#e2e8f0 !important; border-color:#334155 !important; }
  body.dark-mode .mm-gt-btn.mm-gt-active { background:#ef4444 !important; border-color:#ef4444 !important; color:#ffffff !important; }
  body.dark-mode .mm-gt-status { color:#94a3b8 !important; }
  body.dark-mode .mm-gt-status button { background:#0f141c !important; border-color:#334155 !important; color:#f87171 !important; }
"""

    nav_html = (
        '<nav class="mm-langbar notranslate" translate="no" aria-label="Language & Translator Switcher">'
        '<div class="mm-langbar-row">'
        + "".join(native_btns)
        + "".join(quick_btns)
        + more_select
        + '</div>'
        '<div id="mm-gt-status" class="mm-gt-status notranslate" translate="no">'
        '<span id="mm-gt-status-txt"></span>'
        '<button type="button" onclick="mmResetOriginalLang()">Reset / Original</button>'
        '</div>'
        '</nav>'
        '<div id="mm_gt_host" class="notranslate" translate="no" style="display:none !important;position:absolute;left:-9999px;"></div>'
    )

    gt_script = (
        MM_GT_SCRIPT_TEMPLATE
        .replace("__MM_SRC_LANG__", src_lang_js)
        .replace("__MM_ART_ID__", art_id_js)
        .replace("__MM_LOCKED_ENTS__", ents_json)
        .replace("__MM_INC_LANGS__", inc_langs_js)
    )
    return gt_css, nav_html, gt_script



def _detect_official_file_tag(url: str) -> str:
    """Detects official filing attachment type (PDF, XML, XBRL, ZIP, etc.) from URL."""
    s = str(url or "").strip()
    if not s:
        return ""
    try:
        parsed = urllib.parse.urlparse(s)
        path_low = parsed.path.lower()
        qs_low = parsed.query.lower()
        for ext, tag in (
            (".pdf", "PDF"),
            (".xml", "XML"),
            (".xbrl", "XBRL"),
            (".zip", "ZIP"),
            (".xlsx", "Excel"),
            (".xls", "Excel"),
            (".docx", "DOC"),
            (".doc", "DOC"),
            (".csv", "CSV"),
        ):
            if path_low.endswith(ext) or ext in qs_low:
                return tag
    except Exception:
        pass
    return ""


def build_official_file_link_html(url: str, label_text: str, standalone: bool = False) -> str:
    """Builds a clean clickable link for official BSE/NSE/SEBI/RBI/PIB files (PDF, XML, XBRL, etc.)."""
    u = str(url or "").strip()
    if not u.startswith(("http://", "https://")):
        return ""
    ext_tag = _detect_official_file_tag(u)
    disp_label = f"{label_text} ({ext_tag})" if ext_tag else label_text
    esc_u = html.escape(u, quote=True)
    esc_lbl = html.escape(disp_label)
    if standalone:
        return (
            f' &nbsp;|&nbsp; <a href="{esc_u}" target="_blank" rel="noopener noreferrer nofollow" '
            f'style="color:#b91c1c; font-weight:700; text-decoration:none; white-space:nowrap;">'
            f'&#128196; {esc_lbl} &rarr;</a>'
        )
    return (
        f' &nbsp;&bull;&nbsp; <a href="{esc_u}" target="_blank" rel="noopener noreferrer nofollow" '
        f'style="color:#b91c1c; font-weight:700; text-decoration:none; white-space:nowrap;">'
        f'&#128196; {esc_lbl} &rarr;</a>'
    )


def build_daily_news_html(
    lang_code: str,
    draft: dict,
    items: list[dict],
    now_ist: datetime,
    related_posts: list[dict],
    uid_short: str,
    trending_kws: list[str],
) -> str:
    ui = LANG_UI[lang_code]
    now_iso = now_ist.isoformat(timespec="seconds")
    ist_disp = now_ist.strftime("%B %d, %Y, %I:%M %p IST")
    title = str(draft["seo_title"]).strip()
    desc = clean_meta_description(draft.get("meta_description") or title, max_len=152, lang_code=lang_code)
    intro = str(draft["intro_paragraph"]).strip()
    highlights = [str(h).strip() for h in (draft.get("key_highlights") or []) if str(h).strip()][:4]
    faqs = draft.get("faqs") or []
    brief_map = {str(b.get("id") or ""): b for b in (draft.get("news_briefs") or []) if isinstance(b, dict)}
    hero_ph = "__MM_THUMB_URL__"

    entity_about = [
        {"@type": "Organization", "name": it["entity"]}
        for it in items[:6] if it.get("entity")
    ]
    news_schema = json.dumps({
        "@context": "https://schema.org",
        "@type": "NewsArticle",
        "headline": title[:110],
        "description": desc[:160],
        "keywords": ", ".join(list(dict.fromkeys(trending_kws))[:5]),
        "articleSection": "Indian Stock Market",
        "inLanguage": ui["in_lang"],
        "isAccessibleForFree": True,
        "about": entity_about,
        "mainEntityOfPage": {"@type": "WebPage", "@id": f"__MM_URL_{lang_code.upper()}__"},
        "image": [
            {"@type": "ImageObject", "url": hero_ph, "width": 1280, "height": 720, "representativeOfPage": True},
            hero_ph,
        ],
        "datePublished": now_iso,
        "dateModified": now_iso,
        "author": {
            "@type": "Person",
            "name": AUTHOR_NAME,
            "url": f"{SITE_BASE_URL}/about",
            "jobTitle": "Founder & Financial Editor, Market Munafa",
        },
        "publisher": {
            "@type": "Organization",
            "name": "Market Munafa",
            "url": SITE_BASE_URL,
            "logo": {"@type": "ImageObject", "url": SITE_LOGO_URL},
        },
    }, ensure_ascii=False)

    breadcrumb_schema = json.dumps({
        "@context": "https://schema.org",
        "@type": "BreadcrumbList",
        "itemListElement": [
            {"@type": "ListItem", "position": 1, "name": "Home", "item": f"{SITE_BASE_URL}/"},
            {"@type": "ListItem", "position": 2, "name": "Market News", "item": f"{SITE_BASE_URL}/?cat=MARKET%20NEWS"},
            {"@type": "ListItem", "position": 3, "name": title[:90], "item": f"__MM_URL_{lang_code.upper()}__"},
        ],
    }, ensure_ascii=False)

    valid_faq_entities = [
        {
            "@type": "Question",
            "name": re.sub(r"^(?:Q|પ્ર|प्र|கே|ప్ర)\s*[:：]\s*", "", str(f.get("q", "")).strip(), flags=re.I),
            "acceptedAnswer": {"@type": "Answer", "text": str(f.get("a", "")).strip()},
        }
        for f in faqs if isinstance(f, dict) and str(f.get("q") or "").strip() and str(f.get("a") or "").strip()
    ]
    faq_schema_tag = (
        f'<script type="application/ld+json">{json.dumps({"@context": "https://schema.org", "@type": "FAQPage", "mainEntity": valid_faq_entities}, ensure_ascii=False)}</script>'
        if valid_faq_entities else ""
    )

    _locked_news_ents = [str(it.get("entity") or "").strip() for it in items if it.get("entity")]
    gt_css, langbar_html, gt_script = build_mm_translator_css_and_bar(
        article_dom_id=f"mm-market-news-{uid_short}-{lang_code}",
        lang_code=lang_code,
        active_langs=ACTIVE_LANGS,
        live_langs=ACTIVE_LANGS,
        locked_entities=_locked_news_ents,
    )

    highlights_html = ""
    if highlights:
        hl_li = "".join(f"<li style='margin-bottom:7px;'>{html.escape(h)}</li>" for h in highlights)
        highlights_html = f"""
  <div class="mm-kp-box" style="background:#f8fafc; border:1px solid #e2e8f0; border-left:4px solid #b91c1c; border-radius:9px; padding:14px 18px; margin-bottom:22px;">
    <div style="font-size:15.5px; font-weight:800; color:#0f172a; margin-bottom:8px;">{html.escape(ui['highlights_title'])}</div>
    <ul style="margin:0; padding-left:20px; font-size:14.5px; color:#1e293b; line-height:1.72;">{hl_li}</ul>
  </div>"""

    # Separate strictly into Positive FIRST, Negative SECOND — skip any untranslated raw dump!
    pos_entries, neg_entries = [], []
    briefs_list = draft.get("news_briefs") or []
    for raw_idx, it in enumerate(items):
        b = resolve_brief_for_item(it, raw_idx, briefs_list, len(items))
        if not _is_brief_in_target_lang(b, lang_code):
            continue
        ai_sent = str(b.get("sentiment") or "").strip().lower()
        if ai_sent in ("positive", "negative"):
            sent = ai_sent
        else:
            sent = it.get("sentiment") if it.get("sentiment") in ("positive", "negative") else detect_news_sentiment(it.get("category", ""), f"{it.get('raw_title', '')} {it.get('raw_summary', '')}")
        pair = (it, b, sent)
        if sent == "negative":
            neg_entries.append(pair)
        else:
            pos_entries.append(pair)

    ordered_all = pos_entries + neg_entries

    # Quick Positive / Negative Jump Pills Bar
    jump_pills = []
    if pos_entries:
        jump_pills.append(
            f"<a href='#mm-pos-news-{uid_short}' style='display:inline-flex; align-items:center; gap:6px; padding:8px 14px; border-radius:8px; background:#ecfdf5; border:1.5px solid #86efac; color:#166534; font-weight:800; font-size:13.5px; text-decoration:none;'>"
            f"&#9650; {len(pos_entries)} {html.escape(ui['jump_pos'])}</a>"
        )
    if neg_entries:
        jump_pills.append(
            f"<a href='#mm-neg-news-{uid_short}' style='display:inline-flex; align-items:center; gap:6px; padding:8px 14px; border-radius:8px; background:#fef2f2; border:1.5px solid #fca5a5; color:#991b1b; font-weight:800; font-size:13.5px; text-decoration:none;'>"
            f"&#9660; {len(neg_entries)} {html.escape(ui['jump_neg'])}</a>"
        )
    sentiment_bar_html = (
        f"<div style='display:flex; flex-wrap:wrap; gap:10px; margin:0 0 18px 0;'>{''.join(jump_pills)}</div>"
        if jump_pills else ""
    )

    # Summary Table: Positive Rows FIRST, then Negative Rows
    table_rows = []
    for t_idx, (it, b, sent) in enumerate(ordered_all, 1):
        cat_disp = str(b.get("cat_disp") or it["category"]).strip()
        short_hl = str(b.get("short_headline") or it["raw_title"][:75]).strip()
        is_neg = (sent == "negative")
        pill_bg = "#fee2e2" if is_neg else "#dcfce7"
        pill_fg = "#991b1b" if is_neg else "#166534"
        pill_txt = f"&#9660; {html.escape(ui['neg_badge'])}" if is_neg else f"&#9650; {html.escape(ui['pos_badge'])}"
        table_rows.append(
            f"<tr>"
            f"<td class='notranslate' translate='no'><strong>{t_idx}</strong></td>"
            f"<td><a class='mm-tbl-link notranslate' translate='no' href='#{html.escape(it['id'])}' style='color:#0f172a; font-weight:700; text-decoration:none;'>{html.escape(it['entity'])}</a></td>"
            f"<td><span style='display:inline-block; padding:2px 8px; border-radius:5px; background:{pill_bg}; color:{pill_fg}; font-weight:800; font-size:12px; white-space:nowrap;'>{pill_txt}</span></td>"
            f"<td>{html.escape(short_hl)}</td>"
            f"<td>{html.escape(it['source'])}</td>"
            f"</tr>"
        )

    def _render_cards_group(entries_group, is_neg_group):
        accent_border = "#b91c1c" if is_neg_group else "#15803d"
        badge_bg = "#fee2e2" if is_neg_group else "#dcfce7"
        badge_fg = "#991b1b" if is_neg_group else "#166534"
        badge_txt = f"&#9660; {html.escape(ui['neg_badge'])}" if is_neg_group else f"&#9650; {html.escape(ui['pos_badge'])}"
        card_blocks = []
        for idx, (it, b, _) in enumerate(entries_group, 1):
            cat_disp = str(b.get("cat_disp") or it["category"]).strip()
            heading = str(b.get("heading") or f"{it['entity']} — {cat_disp}").strip()
            summary_p = str(b.get("summary") or it["raw_summary"]).strip()
            cap_disp = it["cap_label"]
            if float(it.get("market_cap_cr") or 0) > 0:
                cap_disp = f"{it['cap_label']} (₹{it['market_cap_cr']:,.0f} Cr)"
            meta_bits = [cat_disp]
            if cap_disp and cap_disp not in ("Regulatory", "Policy / Macro", "Listed"):
                meta_bits.append(cap_disp)
            meta_bits.append(it["source"])
            if it.get("time_ist"):
                meta_bits.append(it["time_ist"])
            meta_line_html = " &nbsp;&bull;&nbsp; ".join(html.escape(m) for m in meta_bits if m)
            # Restore official BSE/NSE/SEBI/RBI/PIB file link (PDF, XML, XBRL, or official notice)
            link_inline = build_official_file_link_html(it.get("link", ""), ui["lbl_link"], standalone=False)
            raw_kps = clean_and_filter_key_points(b.get("key_points"), lang_code, it)
            kp_html = ""
            if raw_kps:
                kp_items = "".join(
                    f"<li style='margin-bottom:5px;'>{html.escape(kp)}</li>"
                    for kp in raw_kps
                )
                kp_html = (
                    f"<div class='mm-kp-box' style='background:#f8fafc; border:1px solid #e2e8f0; border-radius:8px; padding:10px 14px; margin:0 0 12px 0;'>"
                    f"<div style='font-size:12.5px; font-weight:800; color:#0f172a; margin-bottom:5px;'>{html.escape(ui['lbl_key_points'])}</div>"
                    f"<ul style='margin:0; padding-left:18px; font-size:14px; color:#1e293b; line-height:1.65;'>{kp_items}</ul>"
                    f"</div>"
                )
            summary_paras = [p.strip() for p in re.split(r"\n\s*\n|\n", summary_p) if p.strip()]
            summary_html = "".join(
                f'<p style="margin:0 0 11px 0; font-size:15.2px; color:#1e293b; line-height:1.78;">{html.escape(para)}</p>'
                for para in summary_paras
            )
            card_blocks.append(f"""
  <div role="region" id="{html.escape(it['id'])}" class="mm-news-card" style="background:#ffffff; border:1px solid #e2e8f0; border-left:4px solid {accent_border}; border-radius:10px; padding:16px 18px; margin-bottom:16px; box-shadow:0 2px 6px rgba(15,23,42,0.03);">
    <div style="margin-bottom:7px;">
      <span style="display:inline-block; padding:3px 9px; border-radius:5px; background:{badge_bg}; color:{badge_fg}; font-size:11.5px; font-weight:800;">{badge_txt}</span>
    </div>
    <h3 style="margin:0 0 10px 0; padding:0; border:none !important; font-size:18.5px; color:#0f172a; line-height:1.38;">{idx}. {html.escape(heading)}</h3>
    {summary_html}{kp_html}
    <div style="font-size:12.5px; color:#64748b; padding-top:8px; border-top:1px dashed #e2e8f0; line-height:1.6;">
      {meta_line_html}{link_inline}
    </div>
  </div>""")
        return "".join(card_blocks)

    sections_html_parts = []
    if pos_entries:
        sections_html_parts.append(f"""
  <div id="mm-pos-news-{uid_short}" class="mm-pos-banner" style="margin:26px 0 14px 0; padding:11px 14px; background:#ecfdf5; border:1px solid #86efac; border-left:5px solid #15803d; border-radius:8px;">
    <h2 style="margin:0; padding:0; border:none !important; font-size:19.5px; color:#14532d; line-height:1.35;">&#9650; {html.escape(ui['pos_sec_title'])} ({len(pos_entries)})</h2>
  </div>
  {_render_cards_group(pos_entries, False)}""")
    if neg_entries:
        sections_html_parts.append(f"""
  <div id="mm-neg-news-{uid_short}" class="mm-neg-banner" style="margin:28px 0 14px 0; padding:11px 14px; background:#fef2f2; border:1px solid #fca5a5; border-left:5px solid #b91c1c; border-radius:8px;">
    <h2 style="margin:0; padding:0; border:none !important; font-size:19.5px; color:#7f1d1d; line-height:1.35;">&#9660; {html.escape(ui['neg_sec_title'])} ({len(neg_entries)})</h2>
  </div>
  {_render_cards_group(neg_entries, True)}""")
    grouped_sections_html = "".join(sections_html_parts)

    faq_cards_list = []
    for f in faqs:
        if not (isinstance(f, dict) and f.get("q") and f.get("a")):
            continue
        q_clean = re.sub(r"^(?:Q|પ્ર|प्र|கே|ప్ర)\s*[:：]\s*", "", str(f["q"]), flags=re.I).strip()
        faq_cards_list.append(
            f"<div class='mm-kp-box' style='background:#f8fafc; border:1px solid #e2e8f0; border-radius:8px; padding:13px 15px; margin-bottom:10px;'>"
            f"<h3 style='margin:0 0 6px 0; font-size:15.5px; font-weight:700; color:#0f172a;'>{html.escape(ui['q_prefix'])} {html.escape(q_clean)}</h3>"
            f"<p style='margin:0; color:#334155; font-size:14.5px; line-height:1.7;'>{html.escape(str(f['a']))}</p></div>"
        )
    faq_cards = "".join(faq_cards_list)

    rel_links = []
    for rp in (related_posts or [])[:3]:
        rp_langs = rp.get("langs") if isinstance(rp.get("langs"), dict) else {}
        rp_loc = rp_langs.get(lang_code) if isinstance(rp_langs.get(lang_code), dict) else {}
        rp_u = str(rp_loc.get("url") or rp.get("url") or "").strip()
        rp_t = str(rp_loc.get("title") or rp.get("title") or "").strip()
        if rp_u.startswith("/"):
            rp_u = f"{SITE_BASE_URL}{rp_u}"
        if rp_u and rp_t:
            rel_links.append(f"<li style='margin-bottom:7px;'><a href='{html.escape(rp_u, quote=True)}' style='color:#b91c1c; font-weight:700; text-decoration:none;'>{html.escape(rp_t)}</a></li>")

    esc_title = html.escape(title, quote=True)
    return f"""
<script type="application/ld+json">{news_schema}</script>
<script type="application/ld+json">{breadcrumb_schema}</script>
{faq_schema_tag}
<style>
{gt_css}
  body.dark-mode .mm-news-art {{ color:#e2e8f0 !important; }}
  body.dark-mode .mm-news-art p, body.dark-mode .mm-news-art li {{ color:#cbd5e1 !important; }}
  body.dark-mode .mm-news-art h2, body.dark-mode .mm-news-art h3 {{ color:#f8fafc !important; }}
  body.dark-mode .mm-news-art .mm-langbar {{ background:#161d28 !important; border-color:#253041 !important; }}
  body.dark-mode .mm-news-art .mm-langbar a {{ background:#0f141c !important; color:#e2e8f0 !important; border-color:#334155 !important; }}
  body.dark-mode .mm-news-art .mm-langbar span[aria-current="page"] {{ background:#ef4444 !important; border-color:#ef4444 !important; color:#ffffff !important; }}
  body.dark-mode .mm-news-art table a {{ color:#93c5fd !important; }}
  body.dark-mode .mm-news-art .mm-news-card, body.dark-mode .mm-news-art .mm-kp-box, body.dark-mode .mm-news-art .mm-disclaimer {{ background:#161d28 !important; border-color:#253041 !important; color:#cbd5e1 !important; }}
  body.dark-mode .mm-news-art .mm-news-card h3, body.dark-mode .mm-news-art .mm-kp-box div, body.dark-mode .mm-news-art .mm-kp-box h3, body.dark-mode .mm-news-art .mm-kp-box strong {{ color:#f8fafc !important; }}
  body.dark-mode .mm-news-art .mm-news-card a {{ color:#93c5fd !important; }}
  body.dark-mode .mm-news-art .mm-pos-banner {{ background:#0f291e !important; border-color:#166534 !important; border-left-color:#22c55e !important; }}
  body.dark-mode .mm-news-art .mm-pos-banner h2 {{ color:#86efac !important; }}
  body.dark-mode .mm-news-art .mm-neg-banner {{ background:#2a1215 !important; border-color:#7f1d1d !important; border-left-color:#ef4444 !important; }}
  body.dark-mode .mm-news-art .mm-neg-banner h2 {{ color:#fca5a5 !important; }}
  body.dark-mode .mm-news-art .mm-also-read {{ background:#1b151a !important; border-color:#4c1d24 !important; border-left-color:#ef4444 !important; }}
  body.dark-mode .mm-news-art .mm-also-read div {{ color:#f8fafc !important; }}
  body.dark-mode .mm-news-art .mm-also-read a {{ color:#f87171 !important; }}
</style>
<article id="mm-market-news-{uid_short}-{lang_code}" class="mm-news-art" style="font-family: {ui['font_css']}; line-height: 1.82; color: #1e293b;">
  <figure style="text-align:center; margin:0 0 16px 0;">
    <img src="{hero_ph}" alt="{esc_title}" title="{esc_title}" width="1280" height="720" loading="eager" fetchpriority="high" style="width:100%; max-width:820px; height:auto; border-radius:12px; box-shadow:0 4px 16px rgba(15,23,42,0.10);" />
    <figcaption style="font-size:12.5px; color:#64748b; margin-top:6px;">{esc_title} | Market Munafa</figcaption>
  </figure>
  <p style="font-size:13px; color:#64748b; text-align:center; margin:0 0 14px 0;">
    <strong>{html.escape(ui['kicker'])}</strong> &nbsp;|&nbsp; {html.escape(ui['byline_prefix'])} <a href="{SITE_BASE_URL}/about" style="color:#0f172a; font-weight:700; text-decoration:none;">{html.escape(AUTHOR_NAME)}</a> &nbsp;|&nbsp; <time datetime="{now_iso}">{ist_disp}</time>
  </p>
  {langbar_html}
  <p style="font-size:16px; color:#0f172a; line-height:1.8; margin-bottom:18px;">{html.escape(intro)}</p>
  {sentiment_bar_html}
  {highlights_html}
  <h2 style="color:#0f172a; font-size:20px; margin:22px 0 10px 0; border-left:4px solid #b91c1c; padding-left:10px;">{html.escape(ui['table_title'])}</h2>
  <div class="mm-table-wrap">
    <table>
      <thead>
        <tr>
          <th>#</th>
          <th>{html.escape(ui['th_entity'])}</th>
          <th>{html.escape(ui['th_impact'])}</th>
          <th>{html.escape(ui['th_headline'])}</th>
          <th>{html.escape(ui['th_source'])}</th>
        </tr>
      </thead>
      <tbody>
        {"".join(table_rows)}
      </tbody>
    </table>
  </div>
  {grouped_sections_html}
  {f'<div style="margin:26px 0 18px 0;"><h2 style="color:#0f172a; font-size:20px; margin:0 0 12px 0; border-left:4px solid #b91c1c; padding-left:10px;">{html.escape(ui["faq_title"])}</h2>{faq_cards}</div>' if faq_cards else ''}
  <div class="mm-also-read" style="margin-top:24px; padding:16px 18px; background:#fffafa; border:1px solid #fecaca; border-left:4px solid #b91c1c; border-radius:8px;">
    <div style="font-size:16px; font-weight:800; color:#0f172a; margin-bottom:10px;">{html.escape(ui['also_read'])}</div>
    <ul style="margin:0; padding-left:20px; line-height:1.75;">
      {"".join(rel_links)}
      <li style="margin-bottom:6px;"><a href="{SITE_BASE_URL}/orders" style="color:#b91c1c; font-weight:700; text-decoration:none;">{html.escape(ui['orders_lbl'])}</a></li>
      <li style="margin-bottom:6px;"><a href="{SITE_BASE_URL}/results" style="color:#b91c1c; font-weight:700; text-decoration:none;">{html.escape(ui['results_lbl'])}</a></li>
      <li><a href="{SITE_BASE_URL}/live-buying" style="color:#b91c1c; font-weight:700; text-decoration:none;">{html.escape(ui['live_lbl'])}</a></li>
    </ul>
  </div>
  <hr style="margin:22px 0; border:0; border-top:1px solid #e2e8f0;" />
  <div class="mm-disclaimer" style="background:#f8fafc; padding:13px 16px; border-radius:8px; border:1px solid #e2e8f0; font-size:13px; color:#475569;">
    <strong>{html.escape(ui['disclaimer_lbl'])}:</strong> {html.escape(ui['disclaimer_txt'])}
  </div>
</article>
{gt_script}
"""


# ==============================================================================
# 9B. STANDALONE BREAKING NEWS ENGINE (SEBI & MAJOR LARGE-CAP STOCKS)
# ==============================================================================
def _extract_max_inr_crore(text: str) -> float:
    """Extracts the largest explicit ₹ Crore / Million / USD Million value mentioned in a filing."""
    s = str(text or "")
    best = 0.0
    for m in re.finditer(r"(?:₹|rs\.?|inr)\s*([0-9,]+(?:\.[0-9]+)?)\s*(crores?|cr\b|billions?|bn\b|millions?|mn\b)", s, flags=re.I):
        try:
            val = float(m.group(1).replace(",", ""))
            unit = m.group(2).lower()
            if "billion" in unit or unit == "bn":
                cr = val * 100.0
            elif "million" in unit or unit == "mn":
                cr = val / 10.0
            else:
                cr = val
            if cr > best:
                best = cr
        except Exception:
            continue
    for m in re.finditer(r"(?:usd|\$)\s*([0-9,]+(?:\.[0-9]+)?)\s*(million|mn|billion|bn)", s, flags=re.I):
        try:
            val = float(m.group(1).replace(",", ""))
            unit = m.group(2).lower()
            cr = val * (8400.0 if ("billion" in unit or unit == "bn") else 8.4)
            if cr > best:
                best = cr
        except Exception:
            continue
    return round(best, 2)


def is_standalone_worthy(item: dict) -> tuple[bool, str, int]:
    """
    ULTRA-STRICT STANDALONE NEWSROOM GATE (Prevents posting spam across 5 languages!):
    ONLY approves a dedicated standalone 5-language post for truly blockbuster market-wide events:
      1) SEBI: ONLY SEBI Board Meeting decisions OR major retail-wide IPO/SME IPO/MF/F&O/Settlement overhauls.
         All routine SEBI notices, adjudication/inspection orders, consultation papers, and minor circulars
         are BLOCKED from standalone (handled inside the single Daily Round-Up post only).
      2) Large-Cap Stocks (>= ₹25,000 Cr): ONLY mega corporate catalysts — Bonus, Stock Split, Buyback,
         Merger/Demerger, USFDA approval/warning, Mega Order/Deal/Prepayment >= ₹500 Cr, or Q1-Q4 Results
         of ₹50,000+ Cr giants.
         ALL promoter open-market buy/sell, Reg 29/Reg 31 pledge/encumbrance disclosures, routine tax/GST notices,
         and small filings stay strictly inside the single Daily All-in-One post!
    """
    if not isinstance(item, dict):
        return False, "", 0
    src = str(item.get("source") or "").lower()
    entity = str(item.get("entity") or "").strip()
    raw_title = str(item.get("raw_title") or "").strip()
    raw_summary = str(item.get("raw_summary") or "").strip()
    cap_label = str(item.get("cap_label") or "").strip()
    mcap_cr = float(item.get("market_cap_cr") or 0.0)
    blob = f"{entity} {raw_title} {raw_summary[:1200]}"

    # 1. SEBI Official: ONLY genuine market-wide retail/investor blockbusters (Board Meetings & major IPO/MF/F&O frameworks)
    if "sebi" in src or entity.upper() == "SEBI":
        if SEBI_ROUTINE_ADMIN_NOISE_RE.search(blob) or STANDALONE_SEBI_BLOCK_RE.search(blob):
            return False, "", 0
        if STANDALONE_SEBI_MEGA_RE.search(blob):
            score = 140
            if re.search(r"\bboard\s+meeting\b", blob, flags=re.I):
                score += 30
            return True, "sebi", score
        return False, "", 0

    # 1B. RBI & PIB Major Policy Blockbusters (MPC/Repo/UPI/Cabinet/FTA/PLI)
    if "rbi" in src or "reserve bank" in entity.lower():
        if REG_ROUTINE_NOISE_RE.search(blob):
            return False, "", 0
        if re.search(r"\b(monetary\s+policy|mpc|repo\s+rate|upi\s+(?:limit|rules|framework)|credit\s+card|nbfc\s+norms|gold\s+loan|lending\s+norms|sovereign\s+gold\s+bond)\b", blob, flags=re.I):
            return True, "rbi", 138
        return False, "", 0
    if "pib" in src or "govt of india" in entity.lower():
        if re.search(r"\b(cabinet\s+(?:approves|clearance|nod)|ccea|free\s+trade|\bfta\b|trade\s+deal|pli\s+scheme|semiconductor|customs\s+duty|defence\s+(?:deal|dac|procurement))\b", blob, flags=re.I):
            return True, "macro", 132
        return False, "", 0

    # 2. Major Large-Cap Stocks (>= ₹25,000 Cr): STRICTLY block Orders, Results, promoter/pledge/Reg 29/Reg 31/minor filings
    if mcap_cr >= STANDALONE_LARGE_CAP_MIN_CR or (cap_label == "Large Cap" and mcap_cr == 0):
        if (
            is_excluded_order_or_declared_result(blob, feed_name=src)
            or is_result_date_intimation(blob, feed_name=src)
            or STANDALONE_TRIVIAL_STOCK_RE.search(blob)
            or "insider" in src
            or "shareholding" in src
        ):
            return False, "", 0
        # Tier A: Unmistakably major corporate events (Bonus, Split, Buyback, Merger/Demerger, USFDA)
        if STANDALONE_MEGA_CORPORATE_RE.search(blob):
            score = 115 + (15 if mcap_cr >= 100000 else (8 if mcap_cr >= 50000 else 0))
            return True, "large_cap", score
        # Tier B: High-value Acquisitions / Debt Prepayment / Capex / QIP — MUST be >= ₹500 Cr (NO Orders!)
        if STANDALONE_VALUE_TRIGGER_RE.search(blob):
            deal_cr = _extract_max_inr_crore(blob)
            if deal_cr >= STANDALONE_MIN_DEAL_CR:
                score = 105 + (15 if deal_cr >= 2000 else 5) + (10 if mcap_cr >= 100000 else 0)
                return True, "large_cap", score

    return False, "", 0


SLUG_STOP_WORDS = {
    "the", "a", "an", "of", "for", "to", "in", "on", "at", "by", "from", "with", "into", "over",
    "and", "or", "its", "their", "this", "that", "has", "have", "are", "was", "were", "will",
    "ltd", "limited", "private", "pvt", "india", "company", "reg", "regulation", "order",
    "intimation", "disclosure", "under", "bse", "nse", "held", "dated", "date", "today",
    "matter", "taken", "key", "regarding", "relating", "pursuant", "press", "release",
    "decisions", "decision", "findings", "overhaul", "updated", "updates", "update", "news",
    "latest", "adjudication", "inspection", "meeting", "board", "new", "major", "big",
    "jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec",
    "january", "february", "march", "april", "june", "july", "august", "september",
    "october", "november", "december", "2025", "2026", "2027", "2028", "crore", "rs", "inr",
}


def sanitize_standalone_slug(candidate_text: str, item: dict, kind: str, now_ist: datetime, lang_code: str = "en", other_lang_slug: str = "") -> str:
    """
    Creates a SHORT, PERMANENT, NEWS-FOCUSED slug (3-5 crisp words, NO date/year clutter!)
    with a DISTINCT Hindi-search slug for `hi` separate from `en`.
    """
    entity_raw = re.sub(r"\b(limited|ltd|private|pvt|india|govt\s+of|pib|exchange)\b", " ", str(item.get("entity") or "market"), flags=re.I)
    ent_toks = [w for w in re.sub(r"[^a-z0-9]+", " ", entity_raw.lower()).split() if len(w) >= 2][:2]
    if kind == "sebi":
        prefix = "sebi"
    elif kind == "rbi":
        prefix = "rbi"
    elif kind == "macro":
        prefix = "india-govt"
    else:
        prefix = "-".join(ent_toks) or "stock"
    prefix_tokens = set(prefix.split("-"))

    clean_src = re.sub(r"(?<=\d),(?=\d)", "", str(candidate_text or "").lower())
    raw_tokens = re.sub(r"[^a-z0-9\s-]", " ", clean_src).replace("-", " ").split()

    kept = []
    seen = set(prefix_tokens)
    for w in raw_tokens:
        if not w or w in seen:
            continue
        if re.fullmatch(r"\d{1,2}(?:st|nd|rd|th)", w) or re.fullmatch(r"20\d{2}", w):
            continue
        if w in SLUG_STOP_WORDS:
            continue
        if len(w) < 2 and not w.isdigit():
            continue
        if w.isdigit() and len(w) > 4:
            continue
        seen.add(w)
        kept.append(w)
        if len(kept) >= 4:
            break

    core = "-".join(kept) if kept else ("niyam" if lang_code == "hi" else "update")
    slug = re.sub(r"-{2,}", "-", f"{prefix}-{core}").strip("-")[:54].rstrip("-")

    if lang_code == "hi" and other_lang_slug and slug == other_lang_slug:
        for old_p, new_p in [
            ("-approval", "-manjuri"), ("-approved", "-manjuri"), ("-rules", "-niyam"),
            ("-policy", "-niti"), ("-dividend", "-dividend-elan"), ("-buyback", "-buyback-ghoshna"),
            ("-merger", "-merger-manjuri"), ("-demerger", "-demerger-plan"), ("-bonus", "-bonus-share"),
            ("-split", "-share-split"), ("-acquisition", "-adhigrahan"),
        ]:
            if old_p in slug:
                slug = slug.replace(old_p, new_p, 1)
                break
        if slug == other_lang_slug:
            slug = f"{slug[:44].rstrip('-')}-hindi-news"
    return slug[:58].rstrip("-")


def make_standalone_slug(item: dict, kind: str, now_ist: datetime, draft: dict = None, lang_code: str = "en", other_lang_slug: str = "") -> str:
    """Builds a short, news-focused permanent slug per language from `url_slug` or headline."""
    if isinstance(draft, dict):
        ai_slug = str(draft.get("url_slug") or "").strip()
        if ai_slug and len(re.findall(r"[a-z]{2,}", ai_slug.lower())) >= 2:
            return sanitize_standalone_slug(ai_slug, item, kind, now_ist, lang_code=lang_code, other_lang_slug=other_lang_slug)
        if lang_code == "en" and draft.get("seo_title"):
            return sanitize_standalone_slug(str(draft["seo_title"]), item, kind, now_ist, lang_code=lang_code)
    return sanitize_standalone_slug(str(item.get("raw_title") or ""), item, kind, now_ist, lang_code=lang_code, other_lang_slug=other_lang_slug)


def verify_standalone_numbers_against_source(draft: dict, item: dict) -> list[str]:
    """200/200 Python Numeric Integrity Guard: checks every ₹ Cr / ₹ करोड़ in standalone article against official PDF/XML/XBRL text."""
    errs = []
    art_blob = " ".join(
        [str(draft.get("seo_title") or ""), str(draft.get("meta_description") or ""), str(draft.get("intro_paragraph") or "")]
        + [str(x) for x in (draft.get("key_highlights") or [])]
        + [f"{s.get('heading','')} {s.get('body','')}" for s in (draft.get("sections") or []) if isinstance(s, dict)]
        + [str(x) for x in (draft.get("impact_points") or [])]
        + [f"{f.get('q','')} {f.get('a','')}" for f in (draft.get("faqs") or []) if isinstance(f, dict)]
    )
    src_blob = f"{item.get('raw_title', '')} {item.get('raw_summary', '')} {item.get('market_cap_cr', '')}".replace(",", "")
    seen_nums = set()
    for m in re.finditer(r"(?:₹|Rs\.?|INR)\s*([0-9,]+(?:\.[0-9]+)?)\s*(?:crores?|cr\.?|करोड़)", art_blob, flags=re.I):
        raw_num = m.group(1).replace(",", "")
        if raw_num in seen_nums:
            continue
        seen_nums.add(raw_num)
        try:
            v = float(raw_num)
        except Exception:
            continue
        if v <= 0:
            continue
        cands = {raw_num, f"{v:.2f}".rstrip("0").rstrip("."), f"{v:.1f}".rstrip("0").rstrip("."), str(int(round(v))), str(int(v))}
        for mult in (10.0, 100.0, 10000000.0):
            mv = v * mult
            if mv >= 10:
                cands.add(str(int(round(mv))))
                cands.add(f"{mv:.2f}".rstrip("0").rstrip("."))
        if not any(re.search(rf"(?<!\d){re.escape(c)}(?!\d)", src_blob) for c in cands if len(c) >= 1):
            errs.append(f"Unverified figure '₹{raw_num} Cr/करोड़' not found in official PDF/XML/XBRL — verify exact unit/number and correct immediately!")
    return errs


def validate_standalone_quality(draft: dict, lang_code: str, item: dict) -> list[str]:
    errs = []
    lname = LANG_UI[lang_code]["name"]
    title = str(draft.get("seo_title") or "").strip()
    meta = str(draft.get("meta_description") or "").strip()
    intro = str(draft.get("intro_paragraph") or "").strip()
    highlights = [str(x).strip() for x in (draft.get("key_highlights") or []) if str(x).strip()]
    sections = [s for s in (draft.get("sections") or []) if isinstance(s, dict) and s.get("heading") and s.get("body")]
    impact_pts = [str(x).strip() for x in (draft.get("impact_points") or []) if str(x).strip()]
    faqs = [f for f in (draft.get("faqs") or []) if isinstance(f, dict) and f.get("q") and f.get("a")]

    max_t = 82 if lang_code == "en" else 98
    if len(title) < 32 or len(title) > max_t:
        errs.append(f"seo_title length ({len(title)}) must be 36-{max_t} chars for Discover/News CTR.")
    if ROBOTIC_TITLE_RE.search(title):
        errs.append(f"seo_title sounds robotic/bot-written ('{title[:65]}'). Rewrite like a Mint/ET/Divya Bhaskar editor using an active verb + concrete ₹ figure or rule change (no 'Overhaul', 'Findings', 'Rules Updated', 'Key Decisions Taken').")
    if len(meta) < 95 or len(meta) > 156:
        errs.append(f"meta_description length ({len(meta)}) must be a complete 100-152 char sentence.")
    if ROBOTIC_META_RE.search(meta):
        errs.append("meta_description sounds AI/bot-written. Rewrite directly with exact verified numbers/decisions — avoid 'released a detailed', 'comprehensive', 'multiple discrepancies', 'in this post'.")
    elif lang_code == "en":
        lw = re.sub(r"[^a-z]", "", meta.split()[-1].lower()) if meta.split() else ""
        if lw in DANGLING_META_ENDINGS:
            errs.append(f"meta_description ends abruptly on '{lw}'. Rewrite as a complete sentence.")

    if len(intro) < 60:
        errs.append("intro_paragraph is too short.")
    if len(highlights) < 3:
        errs.append("key_highlights must contain 3-5 concrete factual bullet points.")
    if len(sections) < 3 or len(sections) > 5:
        errs.append("sections must contain 3 to 4 crisp, focused newspaper sub-sections (no unnecessary bloat!).")
    q_heads = sum(1 for s in sections if "?" in str(s.get("heading") or ""))
    if q_heads < 2:
        errs.append(f"At least 2 section headings must be natural human investor questions ending with '?' (currently {q_heads}).")
    sec_words_total = sum(len(str(s.get("body") or "").split()) for s in sections) + len(intro.split())
    if sec_words_total < 220:
        errs.append(f"Standalone article is too thin ({sec_words_total} words). Aim for a crisp, well-structured 340-480 words.")
    elif sec_words_total > 680:
        errs.append(f"Standalone article is unnecessarily long ({sec_words_total} words). Trim fluff down to a tight, punchy 360-500 words!")
    if len(impact_pts) < 2:
        errs.append("impact_points must contain 2-3 factual investor takeaways.")
    if len(faqs) < 3:
        errs.append("Must include 3 concise factual FAQs.")



    blob = " ".join(
        [title, meta, intro, str(draft.get("impact_box_title") or "")]
        + highlights
        + [f"{s.get('heading','')} {s.get('body','')}" for s in sections]
        + impact_pts
        + [f"{f.get('q','')} {f.get('a','')}" for f in faqs]
    )
    if blob.count("—") > 2:
        errs.append("Too many em-dashes ('—'). Keep at most 1.")
    if ARABIC_URDU_RE.search(blob) or UNSUPPORTED_SCRIPT_RE.search(blob):
        errs.append(f"Foreign/unsupported script detected in {lname}.")
    if lang_code != "en":
        for other_c, rng in SCRIPT_RANGES.items():
            if other_c != lang_code and re.search(f"[{rng}]", blob):
                errs.append(f"Cross-script leak from '{other_c}' in {lname}.")
        mixed_hits = MIXED_SCRIPT_WORD_RE.findall(blob)
        if mixed_hits:
            errs.append(f"Corrupted mixed-script word(s) detected: {mixed_hits[:4]}. NEVER fuse English and {lname} letters inside the same word (e.g., write simple {lname} like 'આદેશ/દંડ' or 'आदेश/जुर्माना').")
        indic_cnt = len(re.findall(f"[{SCRIPT_RANGES[lang_code]}]", blob))
        latin_cnt = len(re.findall(r"[A-Za-z]", blob))
        intro_indic = len(re.findall(f"[{SCRIPT_RANGES[lang_code]}]", intro))
        if indic_cnt < 320 or (indic_cnt / max(indic_cnt + latin_cnt, 1)) < 0.48 or intro_indic < 30:
            errs.append(f"CRITICAL LANGUAGE FAILURE: Article is mostly English ({indic_cnt} {lname} chars vs {latin_cnt} Latin chars). You MUST write EVERY field (seo_title, meta_description, intro_paragraph, key_highlights, sections, impact_points, faqs) 100% in natural {lname} script!")
        else:
            eng_only_hl = sum(1 for h in highlights if len(re.findall(f"[{SCRIPT_RANGES[lang_code]}]", h)) < 8)
            eng_only_sec = sum(1 for s in sections if len(re.findall(f"[{SCRIPT_RANGES[lang_code]}]", str(s.get("body") or ""))) < 25)
            if eng_only_hl > 0 or eng_only_sec > 0:
                errs.append(f"Some bullets ({eng_only_hl}) or section paragraphs ({eng_only_sec}) leaked into English! Rewrite EVERY bullet and section in pure {lname} script.")
    m_ai = STRICT_ZERO_AI_BOT_RE.search(blob)
    if m_ai:
        errs.append(f"Forbidden AI/Bot word '{m_ai.group(0)}' detected — remove completely!")
    hits = [p for p in BANNED_AI_AND_SEBI_PHRASES if p in blob.lower()]
    if hits:
        errs.append(f"Banned AI/SEBI phrases found: {hits[:5]}")
    if lang_code == "hi":
        if re.search(r"\d\s+Cr\b", blob):
            errs.append("Use 'करोड़' instead of English 'Cr' in Hindi prose.")
        if re.search(r"\b\d+\s*(?:months?|years?|days?)\b", blob, flags=re.I):
            errs.append("Use 'महीने/साल/दिन' instead of English timeline units in Hindi prose.")
    errs.extend(verify_standalone_numbers_against_source(draft, item)[:3])
    return errs


def generate_standalone_article_lang(item: dict, kind: str, lang_code: str, date_display: str, trending_kws: list[str], en_title_ref: str = "") -> dict:
    lname = LANG_UI[lang_code]["name"]
    voice_map = {
        "gu": "દિવ્ય ભાસ્કર / ગુજરાત સમાચારના અનુભવી બિઝનેસ રિપોર્ટરની જેમ એકદમ કુદરતી, સીધી અને બોલચાલની ગુજરાતીમાં લખો. અંગ્રેજીનું શાબ્દિક ભાષાંતર કે પુસ્તકિયા શબ્દો બિલકુલ ન વાપરો. રોકાણકારને તરત સમજાય તેવી જીવંત ભાષામાં લખો.",
        "hi": "दैनिक भास्कर / मिंट हिन्दी के अनुभवी बिजनेस रिपोर्टर जैसी सहज, सीधी और बोलचाल की हिन्दी में लिखें। किताबी अनुवाद बिल्कुल न करें, सीधे मुद्दे और आंकड़े साफ बताएं।",
        "ta": "Write like a seasoned Dinamalar / Hindu Tamil business journalist — natural, sharp, contemporary Tamil with exact verified facts.",
        "te": "Write like a seasoned Eenadu / Sakshi Telugu business journalist — natural, sharp, contemporary Telugu with exact verified facts.",
        "en": "Write like a veteran Mint / Economic Times Mumbai desk reporter — crisp, active-voice Indian business English with zero AI clichés.",
    }

    focus_note = (
        "This is a DEDICATED BREAKING ARTICLE on a major SEBI regulatory update / Board Meeting Press Release. "
        "CRITICAL: If `raw_summary` contains multiple agenda items (e.g., A, B, C, D, E, F, G, H), you MUST cover ALL major decisions across the entire release — NOT just the first section! "
        "Lead paragraph 1 straight with the biggest retail/market-impacting decisions & exact numbers (e.g., SME IPO ₹1 lakh application limit, 1-share trading lot, FPI disclosure removal, Monitoring Agency rules, Gold/Silver ETF vaults, MII governance) in plain everyday newspaper style — ZERO bureaucratic legalese."
        if kind == "sebi"
        else "This is a DEDICATED BREAKING ARTICLE on a major Large-Cap Indian stock filing. Start paragraph 1 straight with the concrete numbers, ₹ value, ratio, or order details in plain human newspaper language — ZERO buy/sell calls or target prices."
    )

    source_payload = {
        "entity": item["entity"],
        "category": item["category"],
        "sentiment": item.get("sentiment", "positive"),
        "cap_label": item["cap_label"],
        "market_cap_cr": item.get("market_cap_cr", 0),
        "source": item["source"],
        "time_ist": item.get("time_ist", ""),
        "raw_title": item["raw_title"],
        "raw_summary": str(item.get("raw_summary") or "")[:15500],
    }

    prompt = f"""
You are Sachin Patel, financial editor of Market Munafa, writing a dedicated, high-CTR single-topic breaking news report for {date_display} in {lname}.

{GOOGLE_DISCOVER_HUMAN_MANDATE}

FOCUS:
{focus_note}

LANGUAGE & VOICE:
{voice_map[lang_code]}

LIVE SEARCH KEYWORDS TO WEAVE NATURALLY (ZERO STUFFING):
{", ".join(trending_kws)}

VERIFIED OFFICIAL SOURCE DATA:
{json.dumps(source_payload, ensure_ascii=False, indent=2)}

REQUIREMENTS:
INDEPENDENT LANGUAGE ANGLE (EN vs HI MUST NOT BE TRANSLATIONS OF EACH OTHER!):
- If writing in Hindi (`hi`): Do NOT literally translate the English headline ("{en_title_ref}"). Craft a FRESH, punchy conversational Hindi headline, opening hook, and flow tailored for Hindi Google & Discover readers! Use a Hindi-search Romanized ASCII `url_slug` (e.g. `tata-steel-ninl-merger-manjuri`, DIFFERENT from English slug). Always use 'करोड़' (NEVER 'Cr') and 'महीने/साल/दिन'.
- If writing in English (`en`): Write crisp Mint / Economic Times Mumbai newsdesk English with a sharp 3-5 word English `url_slug` (e.g. `tata-steel-ninl-merger-approval`).

REQUIREMENTS:
1. `seo_title`: Punchy, high-CTR human newspaper headline in {lname} (38-74 chars EN / 40-88 chars HI) with an ACTIVE VERB and the exact verified figure/decision. ZERO robotic templates.
2. `url_slug`: SHORT, focused 3-5 word ASCII slug on the core news ONLY (NO date, NO year, NO filler words!).
3. `meta_description`: ONE crisp newsroom standfirst sentence (102-148 chars) in {lname} stating 1-2 concrete verified numbers/rules directly.
4. `intro_paragraph`: Crisp 2-3 sentence direct human lead starting straight with the verified news.
5. `key_highlights`: 3 to 5 crisp 1-line verified bullet takeaways from the full PDF/XML/XBRL.
6. `sections`: STRICTLY **3 to 4 COMPLETE, WELL-STRUCTURED SUB-SECTIONS** (~95-130 words each, split into 2 short paragraphs separated by `\n\n`, totalling **400 to 540 words** — rich in concrete facts from the PDF/XBRL/XML, ZERO filler!):
   - Read EVERY table row and clause in `raw_summary` carefully and keep 200/200 numeric accuracy (100 Lakhs = 1 Crore!).
   - ALWAYS use **`₹`** (NEVER `Rs` or `Rs.`), keep PSU/stock acronyms in ALL CAPS (`BHEL`, `HAL`, `BEL`, `NTPC`, `ONGC`, `RVNL`, `SBI`), and NEVER put cryptic filing abbreviations (like `LNTP`, `Reg 30`, `LODR`) in `seo_title` — use plain reader-friendly language in the headline and explain technical terms clearly inside the body!
   - At least **2 to 3 section headings MUST be natural human investor QUESTIONS ending with `?`** (e.g., EN: "What exactly did the board approve?", "What does this mean for existing shareholders?" | HI: "कंपनी ने असल में क्या बड़ा फैसला लिया है?", "शेयरधारकों पर इसका क्या असर पड़ेगा?").
   - Write 100% like a real senior Indian financial reporter — ZERO AI/bot/automated/algorithm words, ZERO raw CIN/XBRL jargon, ZERO buy/sell tips.
6. `impact_box_title`: Short {lname} heading (can be a crisp question) for the investor takeaway box.
7. `impact_points`: 2 to 3 concise, strictly factual bullet points on who/what segment is impacted (NO buy/sell advice, NO price targets).
8. `faqs`: 3 crisp, search-intent factual {lname} FAQs answering exact questions readers search on Google.
9. MANDATORY {lname} SCRIPT & CONCRETE NUMBERS RULE:
   - Write EVERY SINGLE JSON value (`seo_title`, `meta_description`, `intro_paragraph`, ALL `key_highlights`, ALL `sections`, `impact_box_title`, ALL `impact_points`, ALL `faqs`) strictly in pure, natural {lname} script. NEVER output English sentences on a non-English page!
   - NEVER fuse Latin and {lname} letters inside the same word (avoid awkward transliterations like "Adjudication" — use plain {lname} words like "આદેશ / દંડ" or "आदेश / जुर्माना").
   - Preserve ALL key ₹ amounts, dates, percentages, and penalty/limit figures from `raw_summary` inside `key_highlights` and `sections` (keep digits in 0-9 and company names / NSE/BSE/SEBI/RBI/IPO/F&O/FPI acronyms in English).

Return ONLY valid JSON:
{{
  "seo_title": "...",
  "url_slug": "short-clean-english-keyword-slug-no-date",
  "meta_description": "...",
  "intro_paragraph": "...",
  "key_highlights": ["...", "...", "..."],
  "sections": [
    {{"heading": "...", "body": "..."}},
    {{"heading": "...", "body": "..."}},
    {{"heading": "...", "body": "..."}}
  ],
  "impact_box_title": "...",
  "impact_points": ["...", "..."],
  "faqs": [
    {{"q": "...", "a": "..."}},
    {{"q": "...", "a": "..."}},
    {{"q": "...", "a": "..."}}
  ]
}}
"""
    draft = clean_human_text(call_gemini_json(prompt, temperature=0.40, label=f"SA-{kind.upper()}-{lang_code.upper()}"))
    for rnd in range(1, 3):
        if draft.get("meta_description"):
            draft["meta_description"] = clean_meta_description(draft["meta_description"], max_len=150, lang_code=lang_code)
        errs = validate_standalone_quality(draft, lang_code, item)
        if not errs:
            return draft
        print(f"   🔧 [SA-{lang_code.upper()}] Polish round {rnd}/2: {errs[:2]}")
        err_lines = "\n- ".join(errs)
        src_ref = json.dumps(source_payload, ensure_ascii=False)
        fix_prompt = f"""
You are the Chief Editor of Market Munafa. Fix EVERY issue below in this {lname} single-topic news JSON so it reads 100% HUMAN-WRITTEN and passes Google Discover & Google News quality checks. Do NOT invent facts.

ISSUES TO FIX:
- {err_lines}

SOURCE FACTS:
{src_ref}

CURRENT JSON:
{json.dumps(draft, ensure_ascii=False)}

Return ONLY the fixed valid JSON.
"""
        try:
            fixed = clean_human_text(call_gemini_json(fix_prompt, temperature=0.22, label=f"SA-FIX-{lang_code.upper()}"))
            if isinstance(fixed, dict) and fixed.get("sections"):
                draft = fixed
        except Exception as exc:
            print(f"   ⚠️ [SA-{lang_code.upper()}] Polish round {rnd} skipped safely: {exc}")
            break
    if draft.get("meta_description"):
        draft["meta_description"] = clean_meta_description(draft["meta_description"], max_len=150, lang_code=lang_code)

    # HARD LANGUAGE & CORRUPTION SAFETY GATE (prevents English text on /gu/ or broken hybrid tokens like एडjudfिकेशन!)
    if lang_code != "en":
        final_blob = " ".join(
            [str(draft.get("seo_title") or ""), str(draft.get("intro_paragraph") or "")]
            + [str(x) for x in (draft.get("key_highlights") or [])]
            + [f"{s.get('heading','')} {s.get('body','')}" for s in (draft.get("sections") or []) if isinstance(s, dict)]
        )
        indic_c = len(re.findall(f"[{SCRIPT_RANGES[lang_code]}]", final_blob))
        latin_c = len(re.findall(r"[A-Za-z]", final_blob))
        bad_mixed = MIXED_SCRIPT_WORD_RE.findall(final_blob)
        if indic_c < 260 or (indic_c / max(indic_c + latin_c, 1)) < 0.42 or bad_mixed:
            print(f"   🚨 [SA-{lang_code.upper()}] Hard language rescue triggered (indic={indic_c}, latin={latin_c}, mixed={bad_mixed[:3]})...")
            rescue_prompt = f"""
Translate and naturally rewrite EVERY SINGLE text field of this JSON into 100% pure, fluent, everyday {lname} script (newspaper journalism style).
STRICT RULES:
1. ZERO English sentences anywhere. Keep ONLY official company names, 0-9 digits, and short acronyms (SEBI, RBI, NSE, BSE, IPO, SME, FPI, ETF, F&O) in English.
2. ZERO mixed Latin+{lname} hybrid words (NEVER write broken words like 'एडjudfिकेशन' — use clean {lname} words).
3. Keep every exact ₹ figure, date, and fact intact.

INPUT JSON:
{json.dumps(draft, ensure_ascii=False)}

Return ONLY valid JSON in pure {lname}.
"""
            try:
                rescued = clean_human_text(call_gemini_json(rescue_prompt, temperature=0.18, label=f"SA-RESCUE-{lang_code.upper()}"))
                if isinstance(rescued, dict) and rescued.get("sections"):
                    draft = rescued
                    if draft.get("meta_description"):
                        draft["meta_description"] = clean_meta_description(draft["meta_description"], max_len=150, lang_code=lang_code)
            except Exception as rexc:
                print(f"   ⚠️ [SA-{lang_code.upper()}] Language rescue call failed: {rexc}")

            # Final verification: abort this standalone post rather than publishing broken/English text on an Indic URL!
            chk_blob = " ".join(
                [str(draft.get("seo_title") or ""), str(draft.get("intro_paragraph") or "")]
                + [str(x) for x in (draft.get("key_highlights") or [])]
                + [f"{s.get('heading','')} {s.get('body','')}" for s in (draft.get("sections") or []) if isinstance(s, dict)]
            )
            ic2 = len(re.findall(f"[{SCRIPT_RANGES[lang_code]}]", chk_blob))
            lc2 = len(re.findall(r"[A-Za-z]", chk_blob))
            if ic2 < 240 or (ic2 / max(ic2 + lc2, 1)) < 0.40:
                raise RuntimeError(f"Aborted {lang_code.upper()} standalone post: output remained non-{lname} (indic={ic2}, latin={lc2})")
    return draft


def build_standalone_article_html(
    lang_code: str,
    draft: dict,
    item: dict,
    kind: str,
    now_ist: datetime,
    daily_roundup_url: str,
    related_posts: list[dict],
    uid_short: str,
    trending_kws: list[str],
) -> str:
    ui = LANG_UI[lang_code]
    now_iso = now_ist.isoformat(timespec="seconds")
    ist_disp = now_ist.strftime("%B %d, %Y, %I:%M %p IST")
    title = str(draft["seo_title"]).strip()
    desc = clean_meta_description(draft.get("meta_description") or title, max_len=152, lang_code=lang_code)
    intro = str(draft["intro_paragraph"]).strip()
    highlights = [str(h).strip() for h in (draft.get("key_highlights") or []) if str(h).strip()][:6]
    sections = [s for s in (draft.get("sections") or []) if isinstance(s, dict) and s.get("heading") and s.get("body")]
    impact_title = str(draft.get("impact_box_title") or ui["sa_impact_default"]).strip()
    impact_pts = [str(p).strip() for p in (draft.get("impact_points") or []) if str(p).strip()][:4]
    faqs = draft.get("faqs") or []
    hero_ph = "__MM_THUMB_URL__"

    is_neg = str(item.get("sentiment") or "").lower() == "negative"
    accent_col = "#b91c1c" if is_neg else ("#1d4ed8" if kind == "sebi" else "#15803d")
    badge_bg = "#fee2e2" if is_neg else ("#dbeafe" if kind == "sebi" else "#dcfce7")
    badge_fg = "#991b1b" if is_neg else ("#1e3a8a" if kind == "sebi" else "#166534")
    badge_txt = "SEBI OFFICIAL" if kind == "sebi" else (f"&#9660; {html.escape(ui['neg_badge'])}" if is_neg else f"&#9650; {html.escape(ui['pos_badge'])}")

    news_schema = json.dumps({
        "@context": "https://schema.org",
        "@type": "NewsArticle",
        "headline": title[:110],
        "description": desc[:160],
        "keywords": ", ".join(list(dict.fromkeys([item["entity"]] + trending_kws))[:5]),
        "articleSection": "SEBI & Regulatory" if kind == "sebi" else "Indian Stock Market",
        "inLanguage": ui["in_lang"],
        "isAccessibleForFree": True,
        "about": [{"@type": "Organization", "name": item["entity"]}],
        "mainEntityOfPage": {"@type": "WebPage", "@id": f"__MM_URL_{lang_code.upper()}__"},
        "image": [
            {"@type": "ImageObject", "url": hero_ph, "width": 1280, "height": 720, "representativeOfPage": True},
            hero_ph,
        ],
        "datePublished": now_iso,
        "dateModified": now_iso,
        "author": {
            "@type": "Person",
            "name": AUTHOR_NAME,
            "url": f"{SITE_BASE_URL}/about",
            "jobTitle": "Founder & Financial Editor, Market Munafa",
        },
        "publisher": {
            "@type": "Organization",
            "name": "Market Munafa",
            "url": SITE_BASE_URL,
            "logo": {"@type": "ImageObject", "url": SITE_LOGO_URL},
        },
    }, ensure_ascii=False)

    cat_param = "SEBI%20NEWS" if kind == "sebi" else "MARKET%20NEWS"
    breadcrumb_schema = json.dumps({
        "@context": "https://schema.org",
        "@type": "BreadcrumbList",
        "itemListElement": [
            {"@type": "ListItem", "position": 1, "name": "Home", "item": f"{SITE_BASE_URL}/"},
            {"@type": "ListItem", "position": 2, "name": "SEBI News" if kind == "sebi" else "Stock News", "item": f"{SITE_BASE_URL}/?cat={cat_param}"},
            {"@type": "ListItem", "position": 3, "name": title[:90], "item": f"__MM_URL_{lang_code.upper()}__"},
        ],
    }, ensure_ascii=False)

    valid_faq_entities = [
        {
            "@type": "Question",
            "name": re.sub(r"^(?:Q|પ્ર|प्र|கே|ప్ర)\s*[:：]\s*", "", str(f.get("q", "")).strip(), flags=re.I),
            "acceptedAnswer": {"@type": "Answer", "text": str(f.get("a", "")).strip()},
        }
        for f in faqs if isinstance(f, dict) and str(f.get("q") or "").strip() and str(f.get("a") or "").strip()
    ]
    faq_schema_tag = (
        f'<script type="application/ld+json">{json.dumps({"@context": "https://schema.org", "@type": "FAQPage", "mainEntity": valid_faq_entities}, ensure_ascii=False)}</script>'
        if valid_faq_entities else ""
    )

    _locked_sa_ents = [str(item.get("entity") or "").strip()] if item.get("entity") else []
    gt_css, langbar_html, gt_script = build_mm_translator_css_and_bar(
        article_dom_id=f"mm-standalone-{uid_short}-{lang_code}",
        lang_code=lang_code,
        active_langs=ACTIVE_LANGS,
        live_langs=ACTIVE_LANGS,
        locked_entities=_locked_sa_ents,
    )

    # Clean journalist-style source line at article footer (NO robotic database metadata boxes!)
    source_footer_line = html.escape(item["source"])
    if kind != "sebi" and float(item.get("market_cap_cr") or 0) > 0:
        source_footer_line = f"{html.escape(item['entity'])} ({html.escape(item['cap_label'])}, ₹{item['market_cap_cr']:,.0f} Cr) &bull; {html.escape(item['source'])}"

    highlights_html = ""
    if highlights:
        hl_li = "".join(f"<li style='margin-bottom:7px;'>{html.escape(h)}</li>" for h in highlights)
        highlights_html = f"""
  <div class="mm-kp-box" style="background:#f8fafc; border:1px solid #e2e8f0; border-left:4px solid {accent_col}; border-radius:10px; padding:15px 18px; margin:18px 0 22px 0;">
    <div style="font-size:16px; font-weight:800; color:#0f172a; margin-bottom:9px;">{html.escape(ui['lbl_key_points'])}</div>
    <ul style="margin:0; padding-left:20px; font-size:15px; color:#1e293b; line-height:1.75;">{hl_li}</ul>
  </div>"""

    sec_blocks = []
    for s in sections:
        body_paras = [p.strip() for p in re.split(r"\n\s*\n|\n", str(s['body']).strip()) if p.strip()]
        p_html = "".join(
            f'<p style="font-size:15.5px; color:#1e293b; line-height:1.82; margin:0 0 14px 0;">{html.escape(p)}</p>'
            for p in body_paras
        )
        sec_blocks.append(f"""
  <h2 style="color:#0f172a; font-size:20.5px; margin:24px 0 10px 0; border-left:4px solid {accent_col}; padding-left:11px; line-height:1.38;">{html.escape(str(s['heading']).strip())}</h2>
  {p_html}""")
    sections_html = "".join(sec_blocks)

    impact_html = ""
    if impact_pts:
        imp_li = "".join(f"<li style='margin-bottom:7px;'>{html.escape(p)}</li>" for p in impact_pts)
        impact_html = f"""
  <div class="mm-kp-box" style="background:#f8fafc; border:1px solid #cbd5e1; border-left:4px solid {accent_col}; border-radius:10px; padding:15px 18px; margin:22px 0;">
    <div style="font-size:16px; font-weight:800; color:#0f172a; margin-bottom:8px;">{html.escape(impact_title)}</div>
    <ul style="margin:0; padding-left:20px; font-size:14.8px; color:#1e293b; line-height:1.75;">{imp_li}</ul>
  </div>"""

    # Official source credit + direct file link (PDF, XML, XBRL, or official release)
    sa_file_link_html = build_official_file_link_html(item.get("link", ""), ui["lbl_link"], standalone=True)
    filing_btn_html = f"""
  <p style="font-size:13.5px; color:#475569; margin:18px 0 22px 0; padding:11px 14px; background:#f8fafc; border-radius:8px; border:1px solid #e2e8f0;" class="mm-kp-box">
    <strong>{html.escape(ui['lbl_source'])}:</strong> {source_footer_line}{sa_file_link_html}
  </p>"""

    faq_cards_list = []
    for f in faqs:
        if not (isinstance(f, dict) and f.get("q") and f.get("a")):
            continue
        q_clean = re.sub(r"^(?:Q|પ્ર|प्र|கே|ప్ర)\s*[:：]\s*", "", str(f["q"]), flags=re.I).strip()
        faq_cards_list.append(
            f"<div class='mm-kp-box' style='background:#f8fafc; border:1px solid #e2e8f0; border-radius:8px; padding:13px 15px; margin-bottom:10px;'>"
            f"<h3 style='margin:0 0 6px 0; font-size:15.5px; font-weight:700; color:#0f172a;'>{html.escape(ui['q_prefix'])} {html.escape(q_clean)}</h3>"
            f"<p style='margin:0; color:#334155; font-size:14.5px; line-height:1.7;'>{html.escape(str(f['a']))}</p></div>"
        )
    faq_cards = "".join(faq_cards_list)

    rel_links = []
    if daily_roundup_url:
        rel_links.append(
            f"<li style='margin-bottom:7px;'><a href='{html.escape(daily_roundup_url, quote=True)}' style='color:#b91c1c; font-weight:700; text-decoration:none;'>{html.escape(ui['sa_roundup_lbl'])}</a></li>"
        )
    for rp in (related_posts or [])[:2]:
        rp_langs = rp.get("langs") if isinstance(rp.get("langs"), dict) else {}
        rp_loc = rp_langs.get(lang_code) if isinstance(rp_langs.get(lang_code), dict) else {}
        rp_u = str(rp_loc.get("url") or rp.get("url") or "").strip()
        rp_t = str(rp_loc.get("title") or rp.get("title") or "").strip()
        if rp_u.startswith("/"):
            rp_u = f"{SITE_BASE_URL}{rp_u}"
        if rp_u and rp_t and rp_u != daily_roundup_url:
            rel_links.append(f"<li style='margin-bottom:7px;'><a href='{html.escape(rp_u, quote=True)}' style='color:#b91c1c; font-weight:700; text-decoration:none;'>{html.escape(rp_t)}</a></li>")

    esc_title = html.escape(title, quote=True)
    return f"""
<script type="application/ld+json">{news_schema}</script>
<script type="application/ld+json">{breadcrumb_schema}</script>
{faq_schema_tag}
<style>
{gt_css}
  body.dark-mode .mm-sa-art {{ color:#e2e8f0 !important; }}
  body.dark-mode .mm-sa-art p, body.dark-mode .mm-sa-art li {{ color:#cbd5e1 !important; }}
  body.dark-mode .mm-sa-art h2, body.dark-mode .mm-sa-art h3 {{ color:#f8fafc !important; }}
  body.dark-mode .mm-sa-art .mm-langbar {{ background:#161d28 !important; border-color:#253041 !important; }}
  body.dark-mode .mm-sa-art .mm-langbar a {{ background:#0f141c !important; color:#e2e8f0 !important; border-color:#334155 !important; }}
  body.dark-mode .mm-sa-art .mm-langbar span[aria-current="page"] {{ background:#ef4444 !important; border-color:#ef4444 !important; color:#ffffff !important; }}
  body.dark-mode .mm-sa-art .mm-kp-box, body.dark-mode .mm-sa-art .mm-disclaimer {{ background:#161d28 !important; border-color:#253041 !important; color:#cbd5e1 !important; }}
  body.dark-mode .mm-sa-art .mm-kp-box div, body.dark-mode .mm-sa-art .mm-kp-box h3, body.dark-mode .mm-sa-art .mm-kp-box strong {{ color:#f8fafc !important; }}
  body.dark-mode .mm-sa-art .mm-also-read {{ background:#1b151a !important; border-color:#4c1d24 !important; border-left-color:#ef4444 !important; }}
  body.dark-mode .mm-sa-art .mm-also-read div {{ color:#f8fafc !important; }}
  body.dark-mode .mm-sa-art .mm-also-read a, body.dark-mode .mm-sa-art .mm-kp-box a {{ color:#f87171 !important; }}
</style>
<article id="mm-standalone-{uid_short}-{lang_code}" class="mm-sa-art" style="font-family: {ui['font_css']}; line-height: 1.82; color: #1e293b;">
  <figure style="text-align:center; margin:0 0 16px 0;">
    <img src="{hero_ph}" alt="{esc_title}" title="{esc_title}" width="1280" height="720" loading="eager" fetchpriority="high" style="width:100%; max-width:820px; height:auto; border-radius:12px; box-shadow:0 4px 16px rgba(15,23,42,0.10);" />
    <figcaption style="font-size:12.5px; color:#64748b; margin-top:6px;">{esc_title} | Market Munafa</figcaption>
  </figure>
  <p style="font-size:13px; color:#64748b; text-align:center; margin:0 0 14px 0;">
    {html.escape(ui['byline_prefix'])} <a href="{SITE_BASE_URL}/about" style="color:#0f172a; font-weight:700; text-decoration:none;">{html.escape(AUTHOR_NAME)}</a> &nbsp;&bull;&nbsp; {html.escape(ui['updated_lbl'])} <time datetime="{now_iso}">{ist_disp}</time>
  </p>
  {langbar_html}
  <p style="font-size:16.5px; color:#0f172a; line-height:1.82; margin-bottom:18px; font-weight:500;">{html.escape(intro)}</p>
  {highlights_html}
  {sections_html}
  {impact_html}
  {filing_btn_html}
  {f'<div style="margin:26px 0 18px 0;"><h2 style="color:#0f172a; font-size:20px; margin:0 0 12px 0; border-left:4px solid {accent_col}; padding-left:10px;">{html.escape(ui["faq_title"])}</h2>{faq_cards}</div>' if faq_cards else ''}
  <div class="mm-also-read" style="margin-top:24px; padding:16px 18px; background:#fffafa; border:1px solid #fecaca; border-left:4px solid #b91c1c; border-radius:8px;">
    <div style="font-size:16px; font-weight:800; color:#0f172a; margin-bottom:10px;">{html.escape(ui['also_read'])}</div>
    <ul style="margin:0; padding-left:20px; line-height:1.75;">
      {"".join(rel_links)}
      <li style="margin-bottom:6px;"><a href="{SITE_BASE_URL}/orders" style="color:#b91c1c; font-weight:700; text-decoration:none;">{html.escape(ui['orders_lbl'])}</a></li>
      <li style="margin-bottom:6px;"><a href="{SITE_BASE_URL}/results" style="color:#b91c1c; font-weight:700; text-decoration:none;">{html.escape(ui['results_lbl'])}</a></li>
      <li><a href="{SITE_BASE_URL}/live-buying" style="color:#b91c1c; font-weight:700; text-decoration:none;">{html.escape(ui['live_lbl'])}</a></li>
    </ul>
  </div>
  <hr style="margin:22px 0; border:0; border-top:1px solid #e2e8f0;" />
  <div class="mm-disclaimer" style="background:#f8fafc; padding:13px 16px; border-radius:8px; border:1px solid #e2e8f0; font-size:13px; color:#475569;">
    <strong>{html.escape(ui['disclaimer_lbl'])}:</strong> {html.escape(ui['disclaimer_txt'])}
  </div>
</article>
{gt_script}
"""


def publish_standalone_breaking_posts(
    all_items: list[dict],
    conn,
    now_ist: datetime,
    today_str: str,
    date_display: str,
    daily_slug: str,
    recent_posts: list[dict],
    daily_state: dict = None,
) -> int:
    """
    Automatically publishes dedicated single-topic 5-language breaking posts for:
      1) Major SEBI regulatory decisions / board meetings / circulars
      2) Major Large-Cap (>= ₹20,000 Cr) stock announcements
    Strictly capped per day & per run, with permanent SQLite deduplication and copyright-free thumbnails.
    """
    if not ENABLE_STANDALONE_POSTS:
        return 0
    already_today = count_standalone_today(conn, today_str)
    remaining_today = max(0, MAX_STANDALONE_POSTS_PER_DAY - already_today)
    if remaining_today <= 0:
        print(f"ℹ️ Standalone breaking post daily cap reached ({already_today}/{MAX_STANDALONE_POSTS_PER_DAY}).")
        return 0

    candidates = []
    for it in all_items:
        ok, kind, score = is_standalone_worthy(it)
        if not ok:
            continue
        # FULL-DETAIL GATE: Never publish a standalone post if full filing/PDF details were not actually read!
        raw_det = str(it.get("raw_summary") or "").strip()
        if len(raw_det) < MIN_STANDALONE_SOURCE_CHARS:
            print(f"   ⏭️ Standalone skipped (insufficient details: {len(raw_det)} chars < {MIN_STANDALONE_SOURCE_CHARS}): {it.get('entity')}")
            continue
        uid, link_key, title_fp = make_permanent_item_uid(str(it.get("raw_title") or ""), str(it.get("link") or ""))
        if is_standalone_published(conn, uid, link_key=link_key, title_fp=title_fp, today_str=today_str):
            continue
        # LIVE WEBSITE PRE-CHECK ("પહેલા જુવે પછી પોસ્ટ કરે"): block if already live from ANY bot!
        dup_live, dup_ref = is_story_already_on_live_website(
            str(it.get("entity") or ""), str(it.get("raw_title") or ""), recent_posts, exclude_slugs={daily_slug}
        )
        if dup_live and not FORCE_REFRESH:
            print(f"   ⏭️ Standalone skipped (already live on website: '{dup_ref}'): {it.get('entity')}")
            mark_standalone_published(conn, uid, today_str, "already-live-dedup", it["entity"], link_key=link_key, title_fp=title_fp)
            continue
        candidates.append((score, kind, uid, link_key, title_fp, it))

    if not candidates:
        print("ℹ️ No new standalone SEBI / Major Large-Cap stories pending right now.")
        return 0

    # Prioritize SEBI first, then largest / highest-impact Large-Cap stories
    candidates.sort(key=lambda x: (x[0], float(x[5].get("event_ts") or 0)), reverse=True)
    to_publish = candidates[: min(remaining_today, MAX_STANDALONE_POSTS_PER_RUN)]

    ym_path = now_ist.strftime("%Y/%m")
    daily_roundup_url = f"{SITE_BASE_URL}/posts/{ym_path}/{daily_slug}"
    published_cnt = 0

    for score, kind, uid, link_key, title_fp, item in to_publish:
        if not GEMINI_LIMITER.can_call(len(ACTIVE_LANGS)):
            print("🛑 Insufficient Gemini quota left for standalone breaking post.")
            break

        prev_sa = get_standalone_record(conn, uid, link_key=link_key, title_fp=title_fp)
        existing_today_slug = (
            str(prev_sa[1]).strip()
            if (prev_sa and prev_sa[1] and str(prev_sa[0]) == today_str and not FORCE_NEW_SLUG)
            else ""
        )
        sa_uid_short = uid[:8]
        sa_kws = fetch_live_trending_keywords([item])

        lang_payloads = {}
        en_draft_for_slug = None
        sa_en_slug = ""
        sa_hi_slug = ""
        try:
            ordered_lcs = ["en"] + [lc for lc in ACTIVE_LANGS if lc != "en"] if "en" in ACTIVE_LANGS else list(ACTIVE_LANGS)
            for lc in ordered_lcs:
                print(f"   📝 [SA-{lc.upper()}] Writing dedicated 100% human {LANG_UI[lc]['name']} article for {item['entity']}...")
                draft = generate_standalone_article_lang(
                    item, kind, lc, date_display, sa_kws,
                    en_title_ref=str((en_draft_for_slug or {}).get("seo_title") or ""),
                )
                if lc == "en":
                    en_draft_for_slug = draft
                    sa_en_slug = existing_today_slug or make_standalone_slug(item, kind, now_ist, draft=draft, lang_code="en")
                    lc_slug = sa_en_slug
                else:
                    lc_slug = make_standalone_slug(item, kind, now_ist, draft=draft, lang_code=lc, other_lang_slug=sa_en_slug)
                    if lc == "hi":
                        sa_hi_slug = lc_slug
                lc_roundup_url = f"{SITE_BASE_URL}/{'' if lc == 'en' else lc + '/'}posts/{ym_path}/{get_daily_slug_for_lang(lc, now_ist)}"
                art_html = build_standalone_article_html(
                    lc, draft, item, kind, now_ist, lc_roundup_url, recent_posts, sa_uid_short, sa_kws
                )
                lang_payloads[lc] = {
                    "title": draft["seo_title"],
                    "slug": lc_slug,
                    "body_html": art_html,
                    "description": clean_meta_description(draft["meta_description"], max_len=152, lang_code=lc),
                }
                time.sleep(1.0)
        except Exception as exc:
            print(f"   ⚠️ Standalone generation failed for {item['entity']}: {exc}")
            continue

        sa_slug = sa_en_slug or existing_today_slug or make_standalone_slug(item, kind, now_ist, draft=en_draft_for_slug, lang_code="en")
        print(f"\n🚀 Publishing Standalone {kind.upper()} Post: [{item['entity']}] -> EN: /{sa_slug} | HI: /{sa_hi_slug or sa_slug}")

        local_thumb = None
        if create_editorial_news_thumbnail:
            if kind == "sebi":
                th_title = "SEBI Key Decisions" if "board" in item["raw_title"].lower() else "SEBI Official Update"
                th_badge = "SEBI BREAKING NEWS"
                th_sub = clean_short_name(item["raw_title"], max_len=66)
                th_pills = ["SEBI OFFICIAL", date_display, "REGULATORY"]
            else:
                co_clean = clean_short_name(item["entity"], max_len=28)
                th_title = co_clean
                th_badge = f"LARGE CAP | {item['category'].upper()[:16]}"
                th_sub = clean_short_name(item["raw_title"].replace(item["entity"], "").strip(" -:|"), max_len=66) or item["category"]
                mcap_pill = f"MCap: Rs.{item['market_cap_cr']:,.0f} Cr" if float(item.get("market_cap_cr") or 0) >= 1000 else "LARGE CAP"
                th_pills = [mcap_pill, item["category"][:22], date_display]
            local_thumb = create_editorial_news_thumbnail(
                company_name=th_title,
                headline=f"{item['entity']} {item['raw_title']}",
                badge_text=th_badge,
                sub_info=th_sub,
                slug_id=f"sa_{sa_uid_short}",
                exchange="SEBI" if kind == "sebi" else "NSE/BSE",
                pills=th_pills,
            )

        if not POST_TO_WEBSITE:
            print(f"   ℹ️ POST_TO_WEBSITE=false; skipped publishing standalone post /{sa_slug}")
            continue

        sa_labels = ["SEBI NEWS", "MARKET NEWS"] if kind == "sebi" else ["STOCK NEWS", "MARKET NEWS"]
        cat_low = str(item.get("category") or "").lower()
        if kind != "sebi":
            if "order" in cat_low:
                sa_labels.append("ORDER WIN")
            elif "result" in cat_low:
                sa_labels.append("RESULTS")
            elif "action" in cat_low or "m&a" in cat_low:
                sa_labels.append("CORPORATE ACTION")

        pub_res = publish_multilingual_to_website(
            lang_payloads=lang_payloads,
            labels=sa_labels,
            thumb_url="",
            local_thumb_path=local_thumb,
            custom_slug=sa_slug,
            auto_redirect=False,
        )
        mark_standalone_published(conn, uid, today_str, sa_slug, item["entity"], link_key=link_key, title_fp=title_fp)
        if isinstance(daily_state, dict):
            sa_list = daily_state.setdefault("standalone_published", [])
            sa_entry = {
                "id": str(item.get("id") or ""),
                "uid": uid,
                "entity": item["entity"],
                "en_title": str((lang_payloads.get("en") or {}).get("title") or item["entity"]),
                "hi_title": str((lang_payloads.get("hi") or {}).get("title") or item["entity"]),
                "en_slug": sa_slug,
                "hi_slug": sa_hi_slug or sa_slug,
                "en_url": pub_res.get("url", ""),
                "hi_url": (pub_res.get("urls") or {}).get("hi", ""),
            }
            sa_list = [x for x in sa_list if isinstance(x, dict) and x.get("id") != sa_entry["id"]]
            sa_list.append(sa_entry)
            daily_state["standalone_published"] = sa_list
            save_daily_state(daily_state)
        published_cnt += 1
        print(f"   🎉 Published Standalone {kind.upper()} Post in ALL {len(ACTIVE_LANGS)} LANGUAGES:")
        for lc, u in (pub_res.get("urls") or {"en": pub_res.get("url")}).items():
            print(f"      🔗 [{lc.upper()}] {u}")

    return published_cnt


# ==============================================================================
# 10. MAIN RUNNER (SINGLE DAILY POST UPDATED ACROSS ALL 5 LANGUAGES)
# ==============================================================================
def main():
    now_ist = get_ist_now()
    today_str = now_ist.strftime("%Y-%m-%d")
    date_display = now_ist.strftime("%d %b %Y")

    conn = init_seen_db()
    daily_state = load_daily_state(conn)
    daily_slug = daily_state["slug"]
    recent_posts = fetch_existing_posts(limit=120)

    print(f"📰 All-in-One Daily Market News Bot [{date_display}] | Slug: {daily_slug} | Collected today: {len(daily_state['items'])}")
    print(f"🌐 Active Languages: {', '.join(lc.upper() for lc in ACTIVE_LANGS)} | Gemini Quota Left: {GEMINI_LIMITER.remaining_today()}/{GEMINI_MAX_PER_DAY}")

    # 1. Fetch all 21 official legal feeds + BSE JSON backup
    raw_entries = []
    for feed_cfg in OFFICIAL_FEEDS:
        fetched = fetch_single_rss_feed(feed_cfg)
        if fetched:
            print(f"   📡 {feed_cfg['name']}: {len(fetched)} today's entries")
            raw_entries.extend(fetched)
    bse_backup = fetch_bse_api_today_backup()
    if bse_backup:
        print(f"   📡 BSE JSON API Backup: {len(bse_backup)} today's entries")
        raw_entries.extend(bse_backup)

    print(f"🔎 Total raw today entries across NSE/BSE/SEBI/RBI/PIB: {len(raw_entries)}")

    # 2. Filter strictly to High-Impact News + Large/Mid/Small Cap (>= ₹500 Cr)
    new_items = filter_and_select_new_items(raw_entries, conn, daily_state["items"], recent_posts=recent_posts)
    if new_items:
        print(f"✅ Added {len(new_items)} new verified updates (SEBI/RBI/PIB protected at TOP):")
        for ni in new_items:
            print(f"   • [{ni['category']}] {ni['entity']} ({ni['cap_label']}) — {ni['source']}")
        # Merge without duplicates, and ALWAYS protect SEBI / RBI / PIB slots from being evicted by stock filings!
        combined = []
        seen_ids = set()
        for it in (new_items + daily_state["items"]):
            if not isinstance(it, dict):
                continue
            iid = str(it.get("id") or "")
            if iid and iid in seen_ids:
                continue
            if iid:
                seen_ids.add(iid)
            combined.append(it)

        reg_protected = [it for it in combined if _is_priority_regulatory(it)]
        other_items = [it for it in combined if not _is_priority_regulatory(it)]
        reg_protected.sort(key=lambda x: (1 if "sebi" in str(x.get("source") or "").lower() else 0, float(x.get("priority") or 0), float(x.get("event_ts") or 0)), reverse=True)
        other_items.sort(key=lambda x: (float(x.get("priority") or 0), float(x.get("market_cap_cr") or 0), float(x.get("event_ts") or 0)), reverse=True)

        max_reg_slots = min(4, MAX_ITEMS_IN_DAILY_POST)
        kept_reg = reg_protected[:max_reg_slots]
        kept_other = other_items[: max(0, MAX_ITEMS_IN_DAILY_POST - len(kept_reg))]
        daily_state["items"] = kept_reg + kept_other
        save_daily_state(daily_state)

    # Backfill details for any already-collected SEBI/RBI/PIB or short PDF filings from earlier runs today
    enriched_existing = False
    for _it in daily_state.get("items") or []:
        if not isinstance(_it, dict) or not _it.get("link"):
            continue
        _src = str(_it.get("source") or "")
        _cur_sum = str(_it.get("raw_summary") or "")
        _is_reg = (
            any(k in _src.upper() for k in ("SEBI", "RBI", "PIB"))
            or _it.get("category") in ("Regulator / Exchange Notice", "Govt Policy & Economy", "Trade Deal & Exports")
        )
        _is_stock_pdf_need = (not _is_reg) and len(_cur_sum) < 550
        if (_is_reg and len(_cur_sum) < 2400) or _is_stock_pdf_need:
            _enriched = enrich_item_details({
                "feed_name": _src or "SEBI Official",
                "scope": "reg" if _is_reg else "stock",
                "title": _it.get("raw_title", ""),
                "summary": _cur_sum,
                "link": _it.get("link", ""),
            })
            if len(_enriched) > len(_cur_sum) + 40:
                _it["raw_summary"] = _enriched
                enriched_existing = True
    if enriched_existing:
        save_daily_state(daily_state)

    all_items = daily_state["items"]
    if not all_items:
        print(f"\nℹ️ No material Large/Mid/Small Cap or Regulator/PIB updates found yet for {date_display}.")
        return

    # LOCKED PERMANENT DAILY DIGEST URLs (NEVER change URL mid-day — zero redirect churn!)
    daily_slug = get_daily_slug(now_ist)
    daily_hi_slug = get_daily_slug_for_lang("hi", now_ist)

    # STEP 3A: Publish Dedicated Large-Cap / Major Policy Standalone Posts FIRST!
    sa_count = publish_standalone_breaking_posts(
        all_items, conn, now_ist, today_str, date_display, daily_slug, recent_posts, daily_state=daily_state
    )
    if sa_count:
        print(f"\n🚀 Total Large-Cap / Major Policy Standalone Posts published this run: {sa_count}")

    # Collect ALL stories published as Standalone today (from daily_state + SQLite) & EXCLUDE them from combined Daily Digest!
    sa_entries_today = [x for x in (daily_state.get("standalone_published") or []) if isinstance(x, dict)]
    sa_ids_today = {str(x.get("id") or "") for x in sa_entries_today if x.get("id")}
    sa_uids_db = {
        str(r[0]) for r in conn.execute(
            "SELECT item_uid FROM standalone_posts WHERE day_key = ? AND slug != 'already-live-dedup'",
            (today_str,),
        ).fetchall()
    }
    digest_items = []
    for it in all_items:
        it_uid, _, _ = make_permanent_item_uid(str(it.get("raw_title") or ""), str(it.get("link") or ""))
        if str(it.get("id") or "") in sa_ids_today or it_uid in sa_uids_db:
            continue
        digest_items.append(it)

    if not digest_items:
        print(f"\n✅ All {len(all_items)} major news story(ies) today were published as dedicated Standalone posts — skipping combined Daily Digest to prevent duplication!")
        return

    lead_item_now, ranked_digest_now = rank_best_news_for_seo(digest_items)
    if ranked_digest_now:
        digest_items = ranked_digest_now
    lead_id_now = str((lead_item_now or {}).get("id") or "")

    items_digest = hashlib.md5(
        json.dumps(
            [(it.get("id", ""), len(str(it.get("raw_summary") or ""))) for it in digest_items],
            ensure_ascii=False,
        ).encode("utf-8")
    ).hexdigest()

    needs_publish = (
        FORCE_REFRESH
        or int(daily_state.get("layout_ver") or 1) < DAILY_LAYOUT_VERSION
        or enriched_existing
        or items_digest != str(daily_state.get("last_published_hash") or "")
        or len(digest_items) != int(daily_state.get("last_published_count") or 0)
        or not all(lc in (daily_state.get("published_langs") or []) for lc in ACTIVE_LANGS)
    )
    if not needs_publish:
        print(f"\n✅ Today's Daily Market News post ({len(digest_items)} non-standalone updates | EN: /{daily_slug} | HI: /{daily_hi_slug}) is already up-to-date.")
        return

    if not GEMINI_LIMITER.can_call(len(ACTIVE_LANGS)):
        print(f"🛑 Insufficient Gemini quota remaining today to update all {len(ACTIVE_LANGS)} languages.")
        return

    trending_kws = fetch_live_trending_keywords(digest_items)
    print(f"📈 Live Google Trends / Search Intent Keywords: {trending_kws}")

    uid_short = hashlib.md5(today_str.encode()).hexdigest()[:8]
    skip_slugs = set([daily_slug, daily_hi_slug, get_daily_slug(now_ist)] + list(daily_state.get("prev_slugs") or []))
    sa_related_links = []
    for sa_e in sa_entries_today:
        if sa_e.get("en_url"):
            sa_related_links.append({
                "title": sa_e.get("en_title") or sa_e.get("entity", ""),
                "url": sa_e.get("en_url"),
                "langs": {
                    "en": {"title": sa_e.get("en_title") or sa_e.get("entity", ""), "url": sa_e.get("en_url")},
                    "hi": {"title": sa_e.get("hi_title") or sa_e.get("en_title") or sa_e.get("entity", ""), "url": sa_e.get("hi_url") or sa_e.get("en_url")},
                },
            })
    other_recent = [
        p for p in recent_posts
        if not any(sk and sk in str(p.get("url") or "") for sk in skip_slugs)
        and str(p.get("url") or "") not in {x["url"] for x in sa_related_links}
    ]
    related_posts = (sa_related_links + other_recent)[:4]

    print(f"\n✍️ Updating LOCKED Daily All-in-One Digest ({len(digest_items)} remaining items; {len(all_items) - len(digest_items)} standalone excluded | EN: /{daily_slug} | HI: /{daily_hi_slug})...")
    lang_payloads = {}
    en_draft_for_ref = None
    ordered_lcs = ["en"] + [lc for lc in ACTIVE_LANGS if lc != "en"] if "en" in ACTIVE_LANGS else list(ACTIVE_LANGS)
    for lc in ordered_lcs:
        print(f"   📝 [{lc.upper()}] Drafting crisp {LANG_UI[lc]['name']} market news brief...")
        draft = generate_market_digest_lang(
            digest_items, lc, date_display, trending_kws,
            en_title_ref=str((en_draft_for_ref or {}).get("seo_title") or ""),
        )
        if lc == "en":
            en_draft_for_ref = draft
        art_html = build_daily_news_html(lc, draft, digest_items, now_ist, related_posts, uid_short, trending_kws)
        lc_daily_slug = daily_slug if lc == "en" else (daily_hi_slug if lc == "hi" else daily_slug)
        lang_payloads[lc] = {
            "title": draft["seo_title"],
            "slug": lc_daily_slug,
            "body_html": art_html,
            "description": clean_meta_description(draft["meta_description"], max_len=152, lang_code=lc),
        }
        time.sleep(1.2)

    print(f"🔒 Locked Daily Digest Slugs (No URL Change) -> EN: /{daily_slug} | HI: /{daily_hi_slug}")

    local_thumb = None
    if create_editorial_news_thumbnail:
        sebi_lead = next((it for it in digest_items if "sebi" in str(it.get("source") or "").lower() or it.get("entity") == "SEBI"), None)
        large_lead = next((it for it in digest_items if it.get("cap_label") == "Large Cap"), None)
        pos_cnt = sum(1 for it in digest_items if it.get("sentiment") != "negative")
        neg_cnt = len(digest_items) - pos_cnt
        top_names = ", ".join(dict.fromkeys(it["entity"] for it in digest_items[:3] if it.get("entity")))

        if sebi_lead:
            thumb_title = "SEBI Key Updates & Market News"
            thumb_badge = "SEBI & MARKET NEWS"
            thumb_sub = f"{top_names} | {len(digest_items)} Updates ({date_display})"
            thumb_headline = f"SEBI {sebi_lead.get('raw_title', '')} {top_names}"
            thumb_pills = ["SEBI OFFICIAL", f"{pos_cnt} Positive", f"{neg_cnt} Negative"]
        elif large_lead:
            lead_co = clean_short_name(large_lead.get("entity", "Market News"), max_len=24)
            thumb_title = f"{lead_co} & Market News"
            thumb_badge = "LARGE CAP | DAILY NEWS"
            thumb_sub = f"{top_names} | {len(digest_items)} Updates ({date_display})"
            thumb_headline = f"{large_lead.get('entity', '')} {large_lead.get('raw_title', '')} {top_names}"
            thumb_pills = ["LARGE CAP", f"{pos_cnt} Positive", f"{neg_cnt} Negative"]
        else:
            thumb_title = f"Market News ({date_display})"
            thumb_badge = "DAILY NEWS | NSE/BSE/SEBI"
            thumb_sub = f"{top_names} | {len(digest_items)} Verified Updates"
            thumb_headline = f"{top_names} & {len(digest_items)} Stock Updates Today"
            thumb_pills = [f"{pos_cnt} Positive", f"{neg_cnt} Negative", "NSE / BSE"]

        local_thumb = create_editorial_news_thumbnail(
            company_name=thumb_title,
            headline=thumb_headline,
            badge_text=thumb_badge,
            sub_info=thumb_sub,
            slug_id=f"mkt_news_{uid_short}",
            exchange="NSE/BSE",
            pills=thumb_pills,
        )

    if not POST_TO_WEBSITE:
        print("ℹ️ POST_TO_WEBSITE=false; skipping publish.")
        return

    pub_res = publish_multilingual_to_website(
        lang_payloads=lang_payloads,
        labels=["MARKET NEWS", "INTRADAY"],
        thumb_url="",
        local_thumb_path=local_thumb,
        custom_slug=daily_slug,
        auto_redirect=False,
    )

    daily_state["slug"] = daily_slug
    daily_state["hi_slug"] = daily_hi_slug
    daily_state["last_lead_id"] = lead_id_now
    daily_state["last_published_count"] = len(digest_items)
    daily_state["last_published_hash"] = items_digest
    daily_state["layout_ver"] = DAILY_LAYOUT_VERSION
    daily_state["published_langs"] = list(ACTIVE_LANGS)
    daily_state["thumb_url"] = pub_res.get("thumbnail") or daily_state.get("thumb_url", "")
    save_daily_state(daily_state)

    print(f"\n🎉 Published SINGLE All-in-One Market News Post ({len(digest_items)} non-standalone updates) in ALL {len(ACTIVE_LANGS)} LANGUAGES:")
    for lc, u in (pub_res.get("urls") or {"en": pub_res.get("url")}).items():
        print(f"   🔗 [{lc.upper()}] {u}")


if __name__ == "__main__":
    main()
