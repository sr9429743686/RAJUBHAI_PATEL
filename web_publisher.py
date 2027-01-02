import base64
import datetime
import hashlib
import html
import io
import json
try:
    from PIL import Image as _PILImage
except ImportError:
    _PILImage = None
import os
import re
import time
from email.utils import format_datetime
from urllib.parse import quote, urljoin
import xml.etree.ElementTree as ET
from xml.sax.saxutils import escape as xml_escape
import requests

IST_TZ = datetime.timezone(datetime.timedelta(hours=5, minutes=30))
PRIMARY_INDEX_PATH = "posts/index.json"
BACKUP_INDEX_PATH = "posts.json"
INDEX_META_PATH = "posts/meta.json"
ORDERS_DATA_PATH = "orders/data.json"
RSS_FEED_PATH = "rss.xml"
RSS_MAX_ITEMS = max(10, min(100, int(os.getenv("RSS_MAX_ITEMS", "30"))))
ENABLE_WEBSUB_PING = os.getenv("ENABLE_WEBSUB_PING", "true").strip().lower() not in ("0", "false", "no")
WEBSUB_HUB_URL = os.getenv("WEBSUB_HUB_URL", "https://pubsubhubbub.appspot.com/").strip('"\' ')
ENABLE_INDEXNOW_PING = os.getenv("ENABLE_INDEXNOW_PING", "true").strip().lower() not in ("0", "false", "no")
INDEXNOW_KEY = os.getenv("INDEXNOW_KEY", "e46d9c76d8b2f204780548f20a189e79").strip('"\' ')
INDEXNOW_ENDPOINT = os.getenv("INDEXNOW_ENDPOINT", "https://api.indexnow.org/indexnow").strip('"\' ')
INDEX_PAGE_SIZE = int(os.getenv("INDEX_PAGE_SIZE", "150"))
MAX_ARCHIVE_PAGES = int(os.getenv("MAX_ARCHIVE_PAGES", "30"))
AUTHOR_NAME = os.getenv("AUTHOR_NAME", "Sachin Patel").strip('"\' ')
GA_MEASUREMENT_ID = os.getenv("GA_MEASUREMENT_ID", "G-N1L369CWM4").strip('"\' ')
WHATSAPP_CHANNEL_URL = os.getenv(
    "WHATSAPP_CHANNEL_URL",
    "https://whatsapp.com/channel/0029VbDO2ieL2ATpYUYuPN2T",
).strip('"\' ')
LANG_ORDER = ("en", "hi", "gu", "ta", "te")

DANGLING_META_ENDINGS = {
    "for", "of", "the", "a", "an", "to", "in", "on", "at", "by", "from", "with",
    "and", "or", "worth", "under", "as", "into", "over", "across", "via", "about",
    "advanced", "modern", "new", "major", "indian", "domestic", "international",
    "various", "key", "total", "fresh", "upgraded", "latest", "official", "specific",
    "enhanced", "extended", "critical", "important", "significant", "technical",
    "operational", "financial", "strategic", "comprehensive", "multiple", "several",
    "certain", "additional", "specialized", "indigenous", "robust", "strong",
}

TICKER_WORKER_URL = os.getenv(
    "TICKER_WORKER_URL",
    "https://mm-live-tracker.sr9429743686.workers.dev",
).strip('"\' ')

LANG_META = {
    "en": {
        "html_lang": "en-IN",
        "og_locale": "en_IN",
        "swg_lang": "en-GB",
        "news_lang": "en",
        "hreflang": "en-IN",
        "font_href": "https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700;800&amp;family=Merriweather:wght@700;900&amp;display=swap",
        "font_css": "'Inter', -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, Arial, sans-serif",
        "serif_css": "'Merriweather', Georgia, serif",
        "pub_label": "Published",
        "by_label": "By",
        "verified_badge": "NSE/BSE Filing Desk",
        "share_wa": "Share on WhatsApp",
        "wa_cta": "Join Market Munafa WhatsApp Channel for Live NSE/BSE Order & Result Alerts",
        "wa_btn": "Join WhatsApp",
    },
    "gu": {
        "html_lang": "gu-IN",
        "og_locale": "gu_IN",
        "swg_lang": "gu",
        "news_lang": "gu",
        "hreflang": "gu-IN",
        "font_href": "https://fonts.googleapis.com/css2?family=Inter:wght@400;600;700;800&amp;family=Merriweather:wght@700;900&amp;family=Noto+Sans+Gujarati:wght@400;600;700;800&amp;display=swap",
        "font_css": "'Inter', 'Noto Sans Gujarati', -apple-system, BlinkMacSystemFont, sans-serif",
        "serif_css": "'Merriweather', 'Noto Sans Gujarati', Georgia, serif",
        "pub_label": "પ્રકાશિત",
        "by_label": "લેખક",
        "verified_badge": "NSE/BSE ફાઈલિંગ ડેસ્ક",
        "share_wa": "WhatsApp પર શેર કરો",
        "wa_cta": "લાઈવ NSE/BSE ઓર્ડર અને રિઝલ્ટ અલર્ટ્સ માટે Market Munafa WhatsApp ચેનલ જોડાઓ",
        "wa_btn": "WhatsApp જોડાઓ",
    },
    "hi": {
        "html_lang": "hi-IN",
        "og_locale": "hi_IN",
        "swg_lang": "hi",
        "news_lang": "hi",
        "hreflang": "hi-IN",
        "font_href": "https://fonts.googleapis.com/css2?family=Inter:wght@400;600;700;800&amp;family=Merriweather:wght@700;900&amp;family=Noto+Sans+Devanagari:wght@400;600;700;800&amp;display=swap",
        "font_css": "'Inter', 'Noto Sans Devanagari', -apple-system, BlinkMacSystemFont, sans-serif",
        "serif_css": "'Merriweather', 'Noto Sans Devanagari', Georgia, serif",
        "pub_label": "प्रकाशित",
        "by_label": "लेखक",
        "verified_badge": "NSE/BSE फाइलिंग डेस्क",
        "share_wa": "WhatsApp पर शेयर करें",
        "wa_cta": "लाइव NSE/BSE ऑर्डर और रिजल्ट अलर्ट के लिए Market Munafa WhatsApp चैनल से जुड़ें",
        "wa_btn": "WhatsApp जुड़ें",
    },
    "ta": {
        "html_lang": "ta-IN",
        "og_locale": "ta_IN",
        "swg_lang": "ta",
        "news_lang": "ta",
        "hreflang": "ta-IN",
        "font_href": "https://fonts.googleapis.com/css2?family=Inter:wght@400;600;700;800&amp;family=Merriweather:wght@700;900&amp;family=Noto+Sans+Tamil:wght@400;600;700;800&amp;display=swap",
        "font_css": "'Inter', 'Noto Sans Tamil', -apple-system, BlinkMacSystemFont, sans-serif",
        "serif_css": "'Merriweather', 'Noto Sans Tamil', Georgia, serif",
        "pub_label": "வெளியிடப்பட்டது",
        "by_label": "எழுதியவர்",
        "verified_badge": "NSE/BSE தரவுப் பிரிவு",
        "share_wa": "WhatsApp-இல் பகிர்க",
        "wa_cta": "நேரடி NSE/BSE ஆர்டர் மற்றும் காலாண்டு முடிவுகளுக்கு Market Munafa WhatsApp சேனலில் இணையுங்கள்",
        "wa_btn": "WhatsApp சேருங்கள்",
    },
    "te": {
        "html_lang": "te-IN",
        "og_locale": "te_IN",
        "swg_lang": "te",
        "news_lang": "te",
        "hreflang": "te-IN",
        "font_href": "https://fonts.googleapis.com/css2?family=Inter:wght@400;600;700;800&amp;family=Merriweather:wght@700;900&amp;family=Noto+Sans+Telugu:wght@400;600;700;800&amp;display=swap",
        "font_css": "'Inter', 'Noto Sans Telugu', -apple-system, BlinkMacSystemFont, sans-serif",
        "serif_css": "'Merriweather', 'Noto Sans Telugu', Georgia, serif",
        "pub_label": "ప్రచురించబడింది",
        "by_label": "రచయిత",
        "verified_badge": "NSE/BSE ఫైలింగ్ డెస్క్",
        "share_wa": "WhatsApp లో షేర్ చేయండి",
        "wa_cta": "లైవ్ NSE/BSE ఆర్డర్ మరియు ఫలితాల అలర్ట్‌ల కోసం Market Munafa WhatsApp ఛానెల్‌లో చేరండి",
        "wa_btn": "WhatsApp చేరండి",
    },
}


class WebPublisher:
    def __init__(
        self,
        gh_token: str | None = None,
        repo: str | None = None,
        branch: str | None = None,
        site_base_url: str | None = None,
    ):
        if gh_token:
            self.gh_token = gh_token.strip()
            self.token_source = "custom_arg"
        else:
            self.gh_token = ""
            self.token_source = "NONE"
            for env_name in ("WEB_GH_TOKEN", "WEB_REPO_TOKEN", "WEB_PUBLISH_TOKEN", "GH_PAT", "GITHUB_TOKEN"):
                cand = (os.getenv(env_name) or "").strip()
                if cand:
                    self.gh_token = cand
                    self.token_source = env_name
                    break

        self.repo = (
            repo
            or os.getenv("WEB_REPO")
            or "sr9429743686/marketmunafa-web"
        ).strip()
        self.branch = (
            branch
            or os.getenv("WEB_BRANCH")
            or "main"
        ).strip()
        self.site_base_url = (
            site_base_url
            or os.getenv("SITE_BASE_URL")
            or os.getenv("BLOG_BASE_URL")
            or "https://marketmunafa.com"
        ).strip().rstrip("/")
        self.use_clean_urls = os.getenv("CLEAN_POST_URLS", "1").strip().lower() not in ("0", "false", "no")
        self.repo_api = f"https://api.github.com/repos/{self.repo}"
        self.api_base = f"{self.repo_api}/contents"
        self.headers = {
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
        }
        if self.gh_token:
            self.headers["Authorization"] = f"Bearer {self.gh_token}"
        self._uploaded_thumb_sm_by_url: dict[str, str] = {}
        self._last_thumb_sm: tuple[str, str | None, bytes | None] = ("", None, None)
        self._pil_warned: bool = False

    def is_configured(self) -> bool:
        return bool(self.gh_token and self.repo)

    def _static_page_url(self, page_slug: str) -> str:
        slug = page_slug.strip().lstrip("/")
        if slug.endswith(".html"):
            slug = slug[:-5]
        suffix = "" if self.use_clean_urls else ".html"
        return f"{self.site_base_url}/{slug}{suffix}"

    @staticmethod
    def _author_for_lang(lang_code: str) -> str:
        lc = (lang_code or "en").strip().upper()
        env_val = (os.getenv(f"AUTHOR_NAME_{lc}") or "").strip('"\' ')
        return env_val or AUTHOR_NAME

    @staticmethod
    def _normalize_url_key(url: str) -> str:
        u = str(url or "").strip().lower().rstrip("/")
        u = re.sub(r"^https?://www\.", "https://", u)
        if u.endswith(".html"):
            u = u[:-5]
        return u

    def _canonicalize_public_url(self, url: str) -> str:
        """Forces non-www canonical host and strips `.html` when CLEAN_POST_URLS is enabled."""
        u = str(url or "").strip()
        if not u:
            return ""
        u = re.sub(r"https?://[a-zA-Z0-9.-]*workers\.dev", self.site_base_url, u, flags=re.IGNORECASE)
        base_host = re.sub(r"^https?://", "", self.site_base_url, flags=re.IGNORECASE).rstrip("/")
        u = re.sub(rf"^https?://www\.{re.escape(base_host)}", self.site_base_url, u, flags=re.IGNORECASE)
        u = re.sub(rf"^http://{re.escape(base_host)}", self.site_base_url, u, flags=re.IGNORECASE)
        if not u.startswith("http"):
            u = urljoin(self.site_base_url + "/", u.lstrip("/"))
        if self.use_clean_urls:
            u = re.sub(r"\.html(?=$|[?#])", "", u, flags=re.IGNORECASE)
        if u == self.site_base_url:
            return f"{self.site_base_url}/"
        return u

    @staticmethod
    def _is_pending_placeholder_html(body_html: str) -> bool:
        """Detects incomplete 'Please wait...' translation placeholders so they are NEVER indexed or added to sitemaps."""
        txt = str(body_html or "")
        if len(re.sub(r"<[^>]+>", " ", txt).strip()) < 160 and any(
            marker in txt
            for marker in (
                "⏳",
                "is being verified and will appear here shortly",
                "હાલ લખાઈ રહ્યો છે",
                "अभी लिखी जा रही है",
                "தற்போது எழுதப்பட்டு வருகிறது",
                "ప్రస్తుతం సిద్ధమవుతోంది",
            )
        ):
            return True
        return False

    @staticmethod
    def _is_junk_or_expired_sitemap_url(url: str, lastmod_str: str = "", today_date: datetime.date | None = None) -> bool:
        """Filters out junk query/JSON/admin URLs and expired intraday pivot URLs (>2 days old) from sitemap.xml."""
        low = str(url or "").strip().lower()
        if not low:
            return True
        if any(bad in low for bad in ("?cat=", "?search=", "?q=", "index.json", "/ipo-upload", "/page-", "-etf-nav-", "-mf-nav-", "-nav-as-on-")):
            return True
        if re.search(r"(intraday-levels|intraday-pivot|intraday-technical|pivot-zones|pivot-data|-pivots-|technical-data|active-stocks-intraday)", low):
            ref_today = today_date or datetime.datetime.now(IST_TZ).date()
            dt_parsed = None
            m_iso = re.search(r"(202\d)-(\d{2})-(\d{2})", low)
            if m_iso:
                try:
                    dt_parsed = datetime.date(int(m_iso.group(1)), int(m_iso.group(2)), int(m_iso.group(3)))
                except Exception:
                    dt_parsed = None
            if dt_parsed is None and lastmod_str:
                try:
                    dt_parsed = datetime.date.fromisoformat(str(lastmod_str).strip()[:10])
                except Exception:
                    dt_parsed = None
            if dt_parsed is None or (ref_today - dt_parsed).days > 2:
                return True
        return False

    @staticmethod
    def _detect_daily_digest_kind(slug: str, labels: list[str] | None, day_tag: str) -> str:
        """
        Identifies whether a post belongs to one of the 3 consolidated daily-digest posts
        for `day_tag` (e.g. '25-dec-2026'). Returns '' for standalone/IPO/pulse posts so
        two distinct standalone stories on the same day are NEVER merged or redirected.
        """
        sl = str(slug or "").strip().lower()
        if not sl or not day_tag or not sl.endswith(f"-{day_tag}"):
            return ""
        up_lbls = [str(x).strip().upper() for x in (labels or []) if str(x).strip()]
        primary = up_lbls[0] if up_lbls else ""
        if primary == "ORDER WINS" and "order-win" in sl:
            return "daily_orders"
        if primary == "STOCKS RESULT" and "result" in sl:
            return "daily_results"
        if primary == "MARKET NEWS" and "INTRADAY" in up_lbls:
            return "daily_market_news"
        return ""

    @staticmethod
    def _build_redirect_html(target_url: str, title: str, lang_code: str = "en") -> str:
        """Lightweight, search-engine-safe instant redirect stub for superseded daily slugs."""
        lc = lang_code if lang_code in LANG_META else "en"
        html_lang = LANG_META[lc]["html_lang"]
        safe_url = html.escape(target_url, quote=True)
        safe_title = html.escape(title or "Market Munafa", quote=True)
        js_url = json.dumps(target_url)
        return (
            f'<!DOCTYPE html>\n'
            f'<html lang="{html_lang}">\n'
            f'<head>\n'
            f'  <meta charset="UTF-8" />\n'
            f'  <meta name="robots" content="noindex, follow" />\n'
            f'  <link rel="canonical" href="{safe_url}" />\n'
            f'  <meta http-equiv="refresh" content="0; url={safe_url}" />\n'
            f'  <title>{safe_title} | Market Munafa</title>\n'
            f'  <script>window.location.replace({js_url});</script>\n'
            f'</head>\n'
            f'<body style="font-family:system-ui,sans-serif;padding:24px;text-align:center;">\n'
            f'  <p>Redirecting to the latest updated report: <a href="{safe_url}">{safe_title}</a></p>\n'
            f'</body>\n'
            f'</html>\n'
        )

    def _find_superseded_daily_slugs(
        self,
        existing_items: list[dict],
        new_slug: str,
        labels: list[str] | None,
        now_ist: datetime.datetime,
    ) -> list[str]:
        """Auto-detects earlier same-day dynamic slugs for the same daily digest."""
        day_tag = now_ist.strftime("%d-%b-%Y").lower()
        today_iso = now_ist.strftime("%Y-%m-%d")
        kind = self._detect_daily_digest_kind(new_slug, labels, day_tag)
        if not kind:
            return []
        superseded: list[str] = []
        seen: set[str] = {str(new_slug).strip().lower()}
        for item in (existing_items or []):
            if not isinstance(item, dict):
                continue
            item_day = str(item.get("iso_date") or "")[:10]
            if item_day and item_day != today_iso:
                continue
            old_sl = str(item.get("slug") or "").strip().lower()
            if not old_sl:
                raw_u = str(item.get("url") or "").strip().rstrip("/")
                old_sl = re.sub(r"\.html$", "", raw_u.rsplit("/", 1)[-1], flags=re.I).lower()
            if not old_sl or old_sl in seen:
                continue
            item_lbls = item.get("labels") if isinstance(item.get("labels"), list) else [item.get("category") or ""]
            if self._detect_daily_digest_kind(old_sl, item_lbls, day_tag) == kind:
                seen.add(old_sl)
                superseded.append(old_sl)
        return superseded

    @staticmethod
    def _extract_writing_style(body_html: str) -> str:
        m = re.search(r'data-writing-style=["\']([A-Za-z0-9_\-]+)["\']', str(body_html or ""), flags=re.IGNORECASE)
        return m.group(1).strip() if m else ""

    @staticmethod
    def slugify(text: str, max_len: int = 80) -> str:
        text = (text or "").lower().strip()
        text = re.sub(r"(\d),(\d)", r"\1\2", text)
        text = re.sub(r"(\d)\.(\d)", r"\1-\2", text)
        text = re.sub(r"(?<=[a-z])\.(?=[a-z])", "", text)
        text = re.sub(r"[^a-z0-9\s-]", " ", text)
        text = re.sub(r"[\s_-]+", "-", text).strip("-")
        if not text:
            return "market-update"
        if len(text) <= max_len:
            return text
        cut = text[:max_len]
        if "-" in cut and text[max_len:max_len + 1] != "-":
            cut = cut.rsplit("-", 1)[0]
        return cut.strip("-") or text[:max_len].strip("-")

    @staticmethod
    def _plain_text_from_html(raw_html: str) -> str:
        cleaned = re.sub(r"<(script|style|noscript)[^>]*>.*?</\1>", " ", str(raw_html or ""), flags=re.IGNORECASE | re.DOTALL)
        cleaned = re.sub(r"<[^>]+>", " ", cleaned)
        return re.sub(r"\s+", " ", html.unescape(cleaned)).strip()

    @staticmethod
    def truncate_text(text: str, max_len: int = 155, lang_code: str = "en") -> str:
        s = re.sub(r"\s+", " ", str(text or "")).strip()
        end_punct = "।" if lang_code == "hi" else "."
        if len(s) <= max_len:
            if s and s[-1] not in ".!?।":
                s += end_punct
            return s
        sentences = re.split(r"(?<=[.!?।])\s+", s)
        if sentences and 85 <= len(sentences[0]) <= max_len:
            return sentences[0].strip()
        cut = s[:max_len].rsplit(" ", 1)[0].rstrip(" ,;:-–—")
        if lang_code == "en":
            parts = cut.split()
            while parts and re.sub(r"[^a-z]", "", parts[-1].lower()) in DANGLING_META_ENDINGS:
                parts.pop()
            cut = " ".join(parts).rstrip(" ,;:-–—")
        if not cut:
            cut = s[:max_len].strip().rstrip(" ,;:-–—")
        if cut and cut[-1] not in ".!?।":
            cut += end_punct
        return cut

    def _clean_internal_static_links(self, body_html: str) -> str:
        if not body_html:
            return body_html
        # Auto-heal broken NSE archive .in links to official .com domain across all bots
        body_html = re.sub(
            r"https?://nsearchives\.nseindia\.in/",
            "https://nsearchives.nseindia.com/",
            body_html,
            flags=re.IGNORECASE,
        )
        if not self.use_clean_urls:
            return body_html
        base_host = re.sub(r"^https?://", "", self.site_base_url, flags=re.IGNORECASE).rstrip("/")
        body_html = re.sub(
            rf"https?://www\.{re.escape(base_host)}",
            self.site_base_url,
            body_html,
            flags=re.IGNORECASE,
        )
        base_esc = re.escape(self.site_base_url)
        body_html = re.sub(
            rf"({base_esc}/(?:results|orders|live-buying|tools|ipo-fundamental|about|contact|privacy|disclaimer))\.html(?=[\"'#?])",
            r"\1",
            body_html,
            flags=re.IGNORECASE,
        )
        body_html = re.sub(
            rf"({base_esc}/(?:(?:gu|hi|ta|te)/)?posts/[^\"'#?\s]+)\.html(?=[\"'#?])",
            r"\1",
            body_html,
            flags=re.IGNORECASE,
        )
        return body_html

    def _inject_schema_url(
        self,
        body_html: str,
        post_url: str,
        in_language: str = "en-IN",
        lang_code: str = "en",
        thumb_url: str = "",
        published_iso: str = "",
        labels: list[str] | None = None,
    ) -> str:
        if not body_html or not post_url or "application/ld+json" not in body_html:
            return body_html
        logo_url = f"{self.site_base_url}/logo.png"
        about_url = self._static_page_url("about")
        expected_author = self._author_for_lang(lang_code)

        def _patch_block(match: re.Match) -> str:
            open_tag, raw_json, close_tag = match.group(1), match.group(2), match.group(3)
            try:
                data = json.loads(raw_json.strip())
            except Exception:
                return match.group(0)
            items = data if isinstance(data, list) else [data]
            changed = False
            for obj in items:
                if isinstance(obj, dict) and obj.get("@type") in ("NewsArticle", "Article", "BlogPosting"):
                    mep = obj.get("mainEntityOfPage")
                    if not isinstance(mep, dict) or mep.get("@id") != post_url:
                        obj["mainEntityOfPage"] = {"@type": "WebPage", "@id": post_url}
                        changed = True
                    if obj.get("url") != post_url:
                        obj["url"] = post_url
                        changed = True
                    if in_language and obj.get("inLanguage") != in_language:
                        obj["inLanguage"] = in_language
                        changed = True
                    if "isAccessibleForFree" not in obj:
                        obj["isAccessibleForFree"] = True
                        changed = True
                    if published_iso:
                        if obj.get("datePublished") != published_iso:
                            obj["datePublished"] = published_iso
                            changed = True
                        if obj.get("dateModified") != published_iso:
                            obj["dateModified"] = published_iso
                            changed = True
                    if thumb_url:
                        cur_img = obj.get("image")
                        has_img_obj = (
                            isinstance(cur_img, dict) and cur_img.get("@type") == "ImageObject"
                        ) or (
                            isinstance(cur_img, list)
                            and any(isinstance(x, dict) and x.get("@type") == "ImageObject" for x in cur_img)
                        )
                        if not has_img_obj:
                            obj["image"] = [
                                {
                                    "@type": "ImageObject",
                                    "url": thumb_url,
                                    "width": 1280,
                                    "height": 720,
                                    "representativeOfPage": True,
                                },
                                thumb_url,
                            ]
                            changed = True
                    auth = obj.get("author")
                    if isinstance(auth, dict):
                        if auth.get("url") != about_url:
                            auth["url"] = about_url
                            changed = True
                        if expected_author and auth.get("name") != expected_author:
                            auth["name"] = expected_author
                            changed = True
                    pub = obj.get("publisher")
                    if isinstance(pub, dict) and isinstance(pub.get("logo"), dict):
                        cur_logo = str(pub["logo"].get("url", ""))
                        if cur_logo.endswith("/assets/logo.png") or not cur_logo:
                            pub["logo"]["url"] = logo_url
                            changed = True
                    # Align generic articleSection to the actual primary category label
                    if labels:
                        cat_raw = str(labels[0] or "").strip()
                        cat_map = {
                            "BANK CREDIT CARDS": "Bank / Credit Cards",
                            "BANK / CREDIT CARDS": "Bank / Credit Cards",
                            "ORDER WINS": "Order Wins",
                            "STOCKS RESULT": "Quarterly Results",
                            "MARKET NEWS": "Market News",
                            "INTRADAY": "Nifty & Intraday",
                            "IPO": "IPO",
                            "GOLD": "Gold",
                            "SILVER": "Silver",
                        }
                        target_sec = cat_map.get(cat_raw.upper(), cat_raw)
                        cur_sec = str(obj.get("articleSection") or "").strip()
                        if target_sec and cur_sec.lower() in ("", "indian stock market", "stock market", "news"):
                            if cur_sec != target_sec:
                                obj["articleSection"] = target_sec
                                changed = True
                    # Clean stale past-year & mismatched-language tokens from schema keywords
                    raw_kw = obj.get("keywords")
                    if raw_kw:
                        cur_yr = datetime.datetime.now(IST_TZ).year
                        if published_iso and re.match(r"^(202\d)-", str(published_iso)):
                            cur_yr = max(cur_yr, int(str(published_iso)[:4]))
                        headline_ctx = f"{obj.get('headline', '')} {post_url}".lower()
                        kw_list = (
                            [k.strip() for k in raw_kw.split(",") if k.strip()]
                            if isinstance(raw_kw, str)
                            else ([str(k).strip() for k in raw_kw if str(k).strip()] if isinstance(raw_kw, list) else [])
                        )
                        wrong_lang_map = {
                            "en": ("in hindi", "in gujarati", "in tamil", "in telugu"),
                            "hi": ("in gujarati", "in tamil", "in telugu", "in english"),
                            "gu": ("in hindi", "in tamil", "in telugu", "in english"),
                            "ta": ("in hindi", "in gujarati", "in telugu", "in english"),
                            "te": ("in hindi", "in gujarati", "in tamil", "in english"),
                        }
                        bad_lang_phrases = wrong_lang_map.get((lang_code or "en").lower(), ())
                        cleaned_kws = []
                        seen_kws = set()
                        for kw in kw_list:
                            kw_l = kw.lower()
                            if any(p in kw_l for p in bad_lang_phrases):
                                continue
                            yrs = [int(y) for y in re.findall(r"\b(202[0-9])\b", kw_l)]
                            if yrs and all(y < cur_yr and str(y) not in headline_ctx for y in yrs):
                                continue
                            if kw_l not in seen_kws:
                                seen_kws.add(kw_l)
                                cleaned_kws.append(kw)
                        if cleaned_kws and len(cleaned_kws) != len(kw_list):
                            obj["keywords"] = ", ".join(cleaned_kws) if isinstance(raw_kw, str) else cleaned_kws
                            changed = True
            if not changed:
                return match.group(0)
            patched = json.dumps(data, ensure_ascii=False)
            return f"{open_tag}{patched}{close_tag}"

        return re.sub(
            r'(<script\s+type=["\']application/ld\+json["\'][^>]*>)(.*?)(</script>)',
            _patch_block,
            body_html,
            flags=re.IGNORECASE | re.DOTALL,
        )

    @staticmethod
    def _validate_final_page_html(page_html: str, canonical_url: str, require_hreflang: bool = False) -> None:
        errors = []
        if '<meta charset="UTF-8"' not in page_html:
            errors.append("Missing <meta charset='UTF-8'> tag.")
        if "max-image-preview:large" not in page_html and 'content="noindex, follow"' not in page_html:
            errors.append("Missing max-image-preview:large robots directive for Google Discover.")
        _js_runtime_globals = {"__MM_GT_ENGINE_INIT__", "__MM_LOCKED_ENTITIES__"}
        leftover_ph = [
            p for p in re.findall(r"__MM_[A-Z0-9_]+__", page_html)
            if p not in _js_runtime_globals
        ]
        if leftover_ph:
            errors.append(f"Unreplaced placeholder(s) found: {sorted(set(leftover_ph))}.")
        if f'href="{html.escape(canonical_url, quote=True)}"' not in page_html:
            errors.append("Canonical URL missing from final HTML.")
        if require_hreflang and 'hreflang="x-default"' not in page_html:
            errors.append("Missing hreflang alternate tags on multilingual page.")
        ld_blocks = re.findall(
            r'<script\s+type=["\']application/ld\+json["\'][^>]*>(.*?)</script>',
            page_html,
            flags=re.IGNORECASE | re.DOTALL,
        )
        for idx, raw_ld in enumerate(ld_blocks, 1):
            try:
                json.loads(raw_ld.strip())
            except Exception as exc:
                errors.append(f"Invalid JSON-LD block #{idx}: {exc}")
        if errors:
            raise ValueError("WebPublisher pre-upload check failed -> " + " | ".join(errors))

    def _get_file_info(self, path: str) -> dict | None:
        url = f"{self.api_base}/{path.lstrip('/')}"
        resp = requests.get(
            url,
            headers=self.headers,
            params={"ref": self.branch},
            timeout=25,
        )
        if resp.status_code == 404:
            return None
        resp.raise_for_status()
        return resp.json()

    def _put_file(self, path: str, content_bytes: bytes, message: str, max_retries: int = 3) -> dict:
        if not self.is_configured():
            raise RuntimeError("WEB_GH_TOKEN or WEB_REPO is missing for WebPublisher.")
        clean_path = path.lstrip("/")
        url = f"{self.api_base}/{clean_path}"
        for attempt in range(1, max_retries + 1):
            existing = self._get_file_info(clean_path)
            payload = {
                "message": message,
                "content": base64.b64encode(content_bytes).decode("ascii"),
                "branch": self.branch,
            }
            if existing and "sha" in existing:
                payload["sha"] = existing["sha"]
            resp = requests.put(url, headers=self.headers, json=payload, timeout=30)
            if resp.status_code in (500, 502, 503, 504) and attempt < max_retries:
                time.sleep(2 * attempt)
                continue
            resp.raise_for_status()
            return resp.json()
        raise RuntimeError(f"Failed to upload {clean_path} after {max_retries} attempts.")

    def _resolve_branch_head_and_tree(self) -> tuple[str, str]:
        br_url = f"{self.repo_api}/branches/{self.branch}"
        r = requests.get(br_url, headers=self.headers, timeout=25)
        if r.status_code == 404:
            repo_r = requests.get(self.repo_api, headers=self.headers, timeout=25)
            if repo_r.status_code == 404:
                raise RuntimeError(
                    f"GitHub API 404 on repo '{self.repo}' (using {self.token_source}). "
                    "Add WEB_GH_TOKEN secret with Contents Read/Write permission on marketmunafa-web in Actions secrets."
                )
            repo_r.raise_for_status()
            default_br = str(repo_r.json().get("default_branch") or "").strip()
            if default_br and default_br != self.branch:
                print(f"   ℹ️ Auto-switched branch from '{self.branch}' to repo default '{default_br}'.")
                self.branch = default_br
                r = requests.get(f"{self.repo_api}/branches/{self.branch}", headers=self.headers, timeout=25)
        r.raise_for_status()
        commit_obj = r.json()["commit"]
        return commit_obj["sha"], commit_obj["commit"]["tree"]["sha"]

    def _commit_files_atomic(self, files_map: dict[str, bytes], message: str) -> str:
        if not self.is_configured():
            raise RuntimeError("WEB_GH_TOKEN or WEB_REPO is missing for WebPublisher.")
        if not files_map:
            return ""
        try:
            head_sha, base_tree_sha = self._resolve_branch_head_and_tree()
            tree_items = []
            blobs_url = f"{self.repo_api}/git/blobs"
            sha_by_digest: dict[str, str] = {}
            for rel_path, raw_bytes in files_map.items():
                digest = hashlib.sha256(raw_bytes).hexdigest()
                blob_sha = sha_by_digest.get(digest)
                if not blob_sha:
                    blob_resp = requests.post(
                        blobs_url,
                        headers=self.headers,
                        json={
                            "content": base64.b64encode(raw_bytes).decode("ascii"),
                            "encoding": "base64",
                        },
                        timeout=30,
                    )
                    blob_resp.raise_for_status()
                    blob_sha = blob_resp.json()["sha"]
                    sha_by_digest[digest] = blob_sha
                tree_items.append({
                    "path": rel_path.lstrip("/"),
                    "mode": "100644",
                    "type": "blob",
                    "sha": blob_sha,
                })
            tree_resp = requests.post(
                f"{self.repo_api}/git/trees",
                headers=self.headers,
                json={"base_tree": base_tree_sha, "tree": tree_items},
                timeout=30,
            )
            tree_resp.raise_for_status()
            new_tree_sha = tree_resp.json()["sha"]
            new_commit_resp = requests.post(
                f"{self.repo_api}/git/commits",
                headers=self.headers,
                json={
                    "message": message,
                    "tree": new_tree_sha,
                    "parents": [head_sha],
                },
                timeout=30,
            )
            new_commit_resp.raise_for_status()
            new_commit_sha = new_commit_resp.json()["sha"]
            patch_url = f"{self.repo_api}/git/refs/heads/{self.branch}"
            patch_resp = requests.patch(
                patch_url,
                headers=self.headers,
                json={"sha": new_commit_sha, "force": False},
                timeout=25,
            )
            patch_resp.raise_for_status()
            return new_commit_sha
        except requests.HTTPError as http_err:
            status = http_err.response.status_code if http_err.response is not None else 0
            if status in (409, 422):
                raise
            print(f"   ⚠️ Atomic Git API failed (HTTP {status}, token={self.token_source}); trying Contents API fallback...")
            for rel_path, raw_bytes in files_map.items():
                self._put_file(rel_path, raw_bytes, f"{message} [{rel_path}]")
            return "contents-api-fallback"

    def _run_with_conflict_retry(self, fn, max_retries: int = 4):
        for attempt in range(1, max_retries + 1):
            try:
                return fn()
            except requests.HTTPError as exc:
                status = exc.response.status_code if exc.response is not None else 0
                if status in (409, 422, 500, 502, 503, 504) and attempt < max_retries:
                    time.sleep(1.8 * attempt)
                    continue
                raise

    def _read_text_file(self, path: str, default: str = "") -> str:
        info = self._get_file_info(path)
        if not info:
            return default
        if info.get("content"):
            raw = base64.b64decode(info["content"])
            return raw.decode("utf-8", errors="replace")
        dl_url = info.get("download_url")
        if dl_url:
            r = requests.get(dl_url, headers=self.headers, timeout=25)
            if r.status_code == 200:
                return r.text
        return default

    def _read_json_list(self, path: str) -> list[dict]:
        raw = self._read_text_file(path, default="[]")
        try:
            data = json.loads(raw)
            return data if isinstance(data, list) else []
        except Exception:
            return []

    def _read_json_dict(self, path: str) -> dict:
        raw = self._read_text_file(path, default="{}")
        try:
            data = json.loads(raw)
            return data if isinstance(data, dict) else {}
        except Exception:
            return {}

    def fetch_existing_posts(self, limit: int = 50) -> list[dict]:
        """posts/index.json અને જરૂર પડે તો ઓટોમેટિક આર્કાઇવ પેજ (posts/page-2.json...) વાંચે છે."""
        try:
            items = self._read_json_list(PRIMARY_INDEX_PATH)
            if not items:
                items = self._read_json_list(BACKUP_INDEX_PATH)
            if len(items) < limit:
                meta = self._read_json_dict(INDEX_META_PATH)
                total_pages = int(meta.get("total_pages") or 1)
                seen_keys = {self._normalize_url_key(x.get("url", "")) for x in items if isinstance(x, dict)}
                for page_no in range(2, min(total_pages, MAX_ARCHIVE_PAGES) + 1):
                    if len(items) >= limit:
                        break
                    extra = self._read_json_list(f"posts/page-{page_no}.json")
                    if not extra:
                        break
                    for x in extra:
                        if not isinstance(x, dict):
                            continue
                        k = self._normalize_url_key(x.get("url", ""))
                        if k and k not in seen_keys:
                            seen_keys.add(k)
                            items.append(x)
            return items[:limit]
        except Exception as e:
            print(f"⚠️ Could not load posts index: {e}")
        return []

    def upload_thumbnail(self, image_bytes: bytes, slug: str, ext: str = "jpg") -> str:
        ext = ext.lstrip(".").lower() or "jpg"
        now = datetime.datetime.now(IST_TZ)
        opt_bytes, opt_ext = self._optimize_full_thumb_bytes(image_bytes, ext=ext, max_kb=72)
        rel_path = f"assets/thumbs/{now.year}/{now.month:02d}/{slug}.{opt_ext}"
        full_url = urljoin(self.site_base_url + "/", rel_path)
        sm_bytes = self._encode_responsive_webp(opt_bytes, target_w=640, target_h=360, max_kb=20)
        if sm_bytes:
            sm_rel = f"assets/thumbs/{now.year}/{now.month:02d}/{slug}-m.webp"
            sm_url = urljoin(self.site_base_url + "/", sm_rel)
            try:
                self._run_with_conflict_retry(
                    lambda: self._commit_files_atomic(
                        {rel_path: opt_bytes, sm_rel: sm_bytes},
                        f"Add optimized thumbnail + WebP for {slug}",
                    )
                )
            except Exception:
                self._put_file(rel_path, opt_bytes, f"Add thumbnail for {slug}")
                self._put_file(sm_rel, sm_bytes, f"Add mobile WebP thumbnail for {slug}")
            self._uploaded_thumb_sm_by_url[self._normalize_url_key(full_url)] = sm_url
        else:
            self._put_file(rel_path, opt_bytes, f"Add thumbnail for {slug}")
        return full_url

    def build_post_html(
        self,
        title: str,
        body_html: str,
        labels: list[str] | None = None,
        description: str = "",
        thumb_url: str = "",
        canonical_url: str = "",
        published_iso: str = "",
        lang_code: str = "en",
        hreflang_urls: dict[str, str] | None = None,
        noindex: bool = False,
    ) -> str:
        lc = lang_code if lang_code in LANG_META else "en"
        lm = LANG_META[lc]
        lc_src = "hi" if lc == "hi" else "en"
        safe_title = html.escape(title, quote=True)
        raw_desc = (description or self._plain_text_from_html(body_html)).strip()
        safe_desc = html.escape(self.truncate_text(raw_desc, max_len=155, lang_code=lc), quote=True)
        pub_date = published_iso or datetime.datetime.now(IST_TZ).isoformat(timespec="seconds")
        pub_display = pub_date[:10]
        pub_year = pub_date[:4]
        primary_cat_raw = labels[0] if labels else "MARKET NEWS"
        cat_display_map = {
            "BANK CREDIT CARDS": "Bank / Credit Cards",
            "BANK / CREDIT CARDS": "Bank / Credit Cards",
            "ORDER WINS": "Order Wins",
            "STOCKS RESULT": "Quarterly Results",
        }
        primary_cat_disp = cat_display_map.get(primary_cat_raw.upper().strip(), primary_cat_raw)
        primary_cat = html.escape(primary_cat_disp, quote=True)
        cat_href = html.escape(f"{self.site_base_url}/?cat={quote(primary_cat_raw)}", quote=True)
        safe_author = html.escape(self._author_for_lang(lc), quote=True)
        safe_canonical = html.escape(canonical_url, quote=True)
        safe_thumb = html.escape(thumb_url, quote=True)
        safe_logo = html.escape(f"{self.site_base_url}/logo.png?v=2", quote=True)
        safe_ticker_url = html.escape(TICKER_WORKER_URL, quote=True)
        wa_share_href = html.escape(
            f"https://api.whatsapp.com/send?text={quote(f'{title} — {canonical_url}')}",
            quote=True,
        )

        url_ipo_hub = html.escape(self._static_page_url("ipo-fundamental"), quote=True)
        url_live_buying = html.escape(self._static_page_url("live-buying"), quote=True)
        url_results = html.escape(self._static_page_url("results"), quote=True)
        url_orders = html.escape(self._static_page_url("orders"), quote=True)
        url_tools = html.escape(self._static_page_url("tools"), quote=True)
        is_noindex = bool(noindex or self._is_pending_placeholder_html(body_html))
        robots_meta_content = (
            "noindex, follow"
            if is_noindex
            else "index, follow, max-image-preview:large, max-snippet:-1, max-video-preview:-1"
        )
        url_about = html.escape(self._static_page_url("about"), quote=True)
        url_contact = html.escape(self._static_page_url("contact"), quote=True)
        url_privacy = html.escape(self._static_page_url("privacy"), quote=True)
        url_disclaimer = html.escape(self._static_page_url("disclaimer"), quote=True)

        hreflang_tags = ""
        og_alt_locales = ""
        lang_top_links = []
        lang_short_labels = {"en": "EN", "gu": "ગુજ", "hi": "हिन्दी", "ta": "தமிழ்", "te": "తెలుగు"}
        if hreflang_urls:
            hl_lines = []
            alt_loc_lines = []
            for code in LANG_ORDER:
                u = hreflang_urls.get(code)
                if not u:
                    continue
                esc_u = html.escape(u, quote=True)
                hl_lines.append(f'  <link rel="alternate" hreflang="{LANG_META[code]["hreflang"]}" href="{esc_u}" />')
                if code != lc:
                    alt_loc_lines.append(f'  <meta property="og:locale:alternate" content="{LANG_META[code]["og_locale"]}" />')
                active_cls = " active" if code == lc else ""
                if code == lc:
                    lang_top_links.append(f'<a class="lang-btn{active_cls}" href="{esc_u}" hreflang="{LANG_META[code]["hreflang"]}" onclick="if(window.mmResetOriginalLang){{event.preventDefault();mmResetOriginalLang();}}">{lang_short_labels[code]}</a>')
                else:
                    lang_top_links.append(f'<a class="lang-btn{active_cls}" href="{esc_u}" hreflang="{LANG_META[code]["hreflang"]}" onclick="if(window.mmClearGtCookie){{mmClearGtCookie();}}">{lang_short_labels[code]}</a>')
            default_u = hreflang_urls.get("en") or canonical_url
            if default_u:
                hl_lines.append(f'  <link rel="alternate" hreflang="x-default" href="{html.escape(default_u, quote=True)}" />')
            if hl_lines:
                hreflang_tags = "\n" + "\n".join(hl_lines)
            if alt_loc_lines:
                og_alt_locales = "\n" + "\n".join(alt_loc_lines)

        top_gt_opts = (
            '<option value="">🌐 Translate ▾</option>'
            '<option value="gu">ગુજરાતી (Gujarati)</option>'
            '<option value="mr">मराठी (Marathi)</option>'
            '<option value="bn">বাংলা (Bengali)</option>'
            '<option value="ta">தமிழ் (Tamil)</option>'
            '<option value="te">తెలుగు (Telugu)</option>'
            '<option value="kn">ಕನ್ನಡ (Kannada)</option>'
            '<option value="ml">മലയാളം (Malayalam)</option>'
            '<option value="ur">اردو (Urdu)</option>'
            '<option value="pa">ਪੰਜਾਬੀ (Punjabi)</option>'
            '<option value="or">ଓଡ଼ିଆ (Odia)</option>'
            '<option value="as">অসমীয়া (Assamese)</option>'
            '<option value="ne">नेपाली (Nepali)</option>'
            '<option value="gom">कोंकणी (Konkani)</option>'
            '<option value="mai">मैथिली (Maithili)</option>'
            '<option value="doi">डोगरी (Dogri)</option>'
            '<option value="sa">संस्कृतम् (Sanskrit)</option>'
            '<option value="sd">सिंधी (Sindhi)</option>'
            '<option value="bho">भोजपुरी (Bhojpuri)</option>'
            '<option value="mni-Mtei">Manipuri</option>'
            '<option value="lus">Mizo</option>'
            '<option value="ar">العربية (Arabic)</option>'
            '<option value="es">Español</option>'
            '<option value="fr">Français</option>'
            '<option value="de">Deutsch</option>'
            '<option value="ja">日本語</option>'
            '<option value="zh-CN">中文</option>'
            '<option value="ko">한국어</option>'
            '<option value="ru">Русский</option>'
            '<option value="pt">Português</option>'
            '<option value="id">Bahasa Indonesia</option>'
            '<option value="tr">Türkçe</option>'
            '<option value="th">ไทย</option>'
            '<option value="vi">Tiếng Việt</option>'
            '<option value="sw">Kiswahili</option>'
        )
        top_gt_select = '<select id="mm-top-gt-select" class="lang-gt-mini notranslate" translate="no" aria-label="Translate Article" onchange="if(this.value&&window.mmTranslateTo){mmTranslateTo(this.value);}">' + top_gt_opts + '</select>'
        ed_langs_html = ("".join(lang_top_links) if lang_top_links else f'<span class="lang-btn active">{lang_short_labels.get(lc, "EN")}</span>') + top_gt_select

        preload_thumb_tag = ""
        if safe_thumb:
            preload_thumb_tag = f'\n  <link rel="preload" as="image" href="{safe_thumb}" fetchpriority="high" />'
            og_image_tags = (
                f'\n  <meta property="og:image" content="{safe_thumb}" />'
                f'\n  <meta property="og:image:width" content="1280" />'
                f'\n  <meta property="og:image:height" content="720" />'
                f'\n  <meta property="og:image:alt" content="{safe_title}" />'
                f'\n  <meta name="twitter:card" content="summary_large_image" />'
                f'\n  <meta name="twitter:image" content="{safe_thumb}" />'
                f'\n  <meta name="twitter:image:alt" content="{safe_title}" />'
            )
        else:
            og_image_tags = '\n  <meta name="twitter:card" content="summary" />'

        safe_ga_id = html.escape(GA_MEASUREMENT_ID, quote=True) if GA_MEASUREMENT_ID else ""
        ga_block = ""

        if "<table" in body_html.lower():
            _tbl_protected = []
            def _save_tbl(m):
                _tbl_protected.append(m.group(0))
                return f"__MM_TBL_PROT_{len(_tbl_protected) - 1}__"
            body_html = re.sub(
                r'<div\b[^>]*class=["\'][^"\']*mm-table-wrap[^"\']*["\'][^>]*>\s*<table\b.*?</table>\s*</div>',
                _save_tbl,
                body_html,
                flags=re.IGNORECASE | re.DOTALL,
            )
            body_html = re.sub(
                r'(<table\b.*?</table>)',
                r'<div class="mm-table-wrap">\1</div>',
                body_html,
                flags=re.IGNORECASE | re.DOTALL,
            )
            for _ti, _tb in enumerate(_tbl_protected):
                body_html = body_html.replace(f"__MM_TBL_PROT_{_ti}__", _tb)

        thumb_block = ""
        if safe_thumb and "<img" not in body_html.lower():
            thumb_block = (
                f'\n      <figure class="lead-fig">'
                f'<img src="{safe_thumb}" alt="{safe_title}" width="1280" height="720" loading="eager" decoding="async" fetchpriority="high" />'
                f'</figure>'
            )

        wa_box = ""
        if WHATSAPP_CHANNEL_URL:
            safe_wa = html.escape(WHATSAPP_CHANNEL_URL, quote=True)
            wa_box = f"""
      <div class="wa-cta-box">
        <span>{html.escape(lm["wa_cta"])}</span>
        <a href="{safe_wa}" target="_blank" rel="noopener noreferrer">{html.escape(lm["wa_btn"])}</a>
      </div>"""

        return f"""<!DOCTYPE html>
<html lang="{lm['html_lang']}">
<head>
  <meta charset="UTF-8" />
{ga_block}  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>{safe_title} | Market Munafa</title>
  <meta name="description" content="{safe_desc}" />
  <meta name="author" content="{safe_author}" />
  <meta name="robots" content="{robots_meta_content}" />
  <link rel="canonical" href="{safe_canonical}" />{hreflang_tags}{preload_thumb_tag}
  <link rel="alternate" type="application/rss+xml" title="Market Munafa RSS Feed" href="{self.site_base_url}/rss.xml" />
  <link rel="icon" type="image/png" sizes="48x48" href="{safe_logo}" />
  <link rel="icon" type="image/png" sizes="192x192" href="{safe_logo}" />
  <link rel="shortcut icon" type="image/png" href="{safe_logo}" />
  <link rel="apple-touch-icon" sizes="180x180" href="{safe_logo}" />
  <meta property="og:site_name" content="Market Munafa" />
  <meta property="og:locale" content="{lm['og_locale']}" />{og_alt_locales}
  <meta property="og:type" content="article" />
  <meta property="og:title" content="{safe_title}" />
  <meta property="og:description" content="{safe_desc}" />
  <meta property="og:url" content="{safe_canonical}" />
  <meta property="article:section" content="{primary_cat}" />
  <meta property="article:published_time" content="{pub_date}" />
  <meta property="article:modified_time" content="{pub_date}" />{og_image_tags}
  <meta name="twitter:title" content="{safe_title}" />
  <meta name="twitter:description" content="{safe_desc}" />
  <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin="anonymous" />
  <link rel="stylesheet" href="{lm['font_href']}" media="print" onload="this.media='all'" />
  <noscript><link rel="stylesheet" href="{lm['font_href']}" /></noscript>
  <meta name="google-adsense-account" content="ca-pub-2926661046211880" />
  <script async src="https://pagead2.googlesyndication.com/pagead/js/adsbygoogle.js?client=ca-pub-2926661046211880" crossorigin="anonymous"></script>
  <style>
    :root {{
      --paper: #ffffff;
      --paper-alt: #f7f8fa;
      --ink: #111827;
      --ink-soft: #374151;
      --muted: #6b7280;
      --rule: #e5e7eb;
      --rule-strong: #111827;
      --accent: #b91c1c;
      --accent-blue: #1d4ed8;
      --accent-green: #047857;
      --up: #15803d;
      --dn: #b91c1c;
      --serif: {lm['serif_css']};
      --sans: {lm['font_css']};
    }}
    body.dark-mode {{
      color-scheme: dark;
      --paper: #0f141c;
      --paper-alt: #161d28;
      --ink: #f3f4f6;
      --ink-soft: #d1d5db;
      --muted: #9ca3af;
      --rule: #253041;
      --rule-strong: #f3f4f6;
      --accent: #f87171;
      --accent-blue: #60a5fa;
      --accent-green: #34d399;
      --up: #4ade80;
      --dn: #f87171;
    }}
    * {{ box-sizing: border-box; margin: 0; padding: 0; }}
    html, body {{ width: 100%; background: var(--paper); color: var(--ink); }}
    body {{ font-family: var(--sans); font-size: 15.5px; line-height: 1.72; -webkit-font-smoothing: antialiased; }}
    a {{ color: inherit; text-decoration: none; }}
    a:hover {{ color: var(--accent); }}
    img {{ max-width: 100%; height: auto; }}

    /* 1. Ultra-Slim Newspaper Edition Bar (Matches index.html) */
    .edition-bar {{ background: var(--paper-alt); border-bottom: 1px solid var(--rule); font-size: 12px; color: var(--muted); }}
    .edition-in {{ max-width: 1240px; margin: 0 auto; padding: 6px 16px; display: flex; justify-content: space-between; align-items: center; gap: 10px; }}
    .ed-left {{ display: flex; align-items: center; gap: 8px; flex-wrap: wrap; }}
    .dot-live {{ width: 7px; height: 7px; border-radius: 50%; background: #9ca3af; display: inline-block; }}
    .dot-live.open {{ background: #16a34a; box-shadow: 0 0 6px #16a34a; }}
    .ed-langs {{ display: flex; align-items: center; gap: 4px; }}
    .lang-btn {{ background: transparent; border: 1px solid transparent; color: var(--muted); font-size: 12px; font-weight: 600; padding: 2px 7px; border-radius: 3px; text-decoration: none; }}
    .lang-btn.active {{ background: var(--ink); color: var(--paper); font-weight: 700; }}
    .lang-gt-mini {{ background: var(--paper); color: var(--ink); border: 1px solid var(--rule); border-radius: 4px; padding: 2px 6px; font-size: 11.5px; font-weight: 700; font-family: inherit; cursor: pointer; max-width: 125px; }}
    .goog-te-banner-frame, iframe.goog-te-banner-frame, .VIpgJd-ZVi9od-ORHb-OEVmcd, .skiptranslate > iframe {{ display:none !important; visibility:hidden !important; height:0 !important; }}
    body {{ top:0 !important; position:static !important; }}
    #goog-gt-tt, .goog-te-balloon-frame, .VIpgJd-ZVi9od-aZ2wEe-wOHMyf {{ display:none !important; }}
    .goog-text-highlight {{ background:transparent !important; box-shadow:none !important; }}
    span.notranslate {{ unicode-bidi:isolate; }}

    /* 2. Crisp Single-Row Newspaper Masthead */
    .masthead {{ background: var(--paper); border-bottom: 2px solid var(--rule-strong); position: sticky; top: 0; z-index: 90; }}
    .mast-in {{ max-width: 1240px; margin: 0 auto; padding: 10px 16px; display: grid; grid-template-columns: auto 1fr auto; align-items: center; gap: 12px; }}
    .icon-btn {{ background: transparent; border: 1px solid var(--rule); color: var(--ink); width: 36px; height: 36px; border-radius: 6px; display: inline-flex; align-items: center; justify-content: center; cursor: pointer; font-size: 17px; font-weight: 700; }}
    .icon-btn:hover {{ background: var(--paper-alt); }}
    .mast-brand {{ display: inline-flex; align-items: center; justify-content: center; gap: 9px; }}
    .mast-brand img {{ width: 30px; height: 30px; border-radius: 6px; object-fit: cover; }}
    .mast-name {{ font-family: var(--serif); font-size: 24px; font-weight: 900; letter-spacing: -0.5px; color: var(--ink); line-height: 1; }}
    .mast-name span {{ color: var(--accent); }}
    .mast-right {{ display: flex; align-items: center; gap: 6px; }}

    /* 3. Clean Section Strip */
    .section-strip {{ background: var(--paper); border-bottom: 1px solid var(--rule); }}
    .sec-nav-in {{ max-width: 1240px; margin: 0 auto; padding: 0 16px; display: flex; align-items: center; gap: 2px; overflow-x: auto; scrollbar-width: none; }}
    .sec-nav-in::-webkit-scrollbar {{ display: none; }}
    .sec-nav-in a {{ padding: 10px 11px; font-size: 12.8px; font-weight: 700; color: var(--ink-soft); white-space: nowrap; border-bottom: 2px solid transparent; }}
    .sec-nav-in a:hover {{ color: var(--accent); border-bottom-color: var(--accent); }}
    .sec-nav-in a.sec-tool-link {{ color: var(--accent-green); }}

    /* 4. Live Indices Ticker Strip */
    .ticker-bar {{ background: var(--paper-alt); border-bottom: 1px solid var(--rule); font-variant-numeric: tabular-nums; min-height: 34px; }}
    .ticker-in {{ max-width: 1240px; margin: 0 auto; padding: 7px 16px; display: flex; align-items: center; gap: 16px; overflow-x: auto; scrollbar-width: none; font-size: 12.5px; min-height: 33px; }}
    .ticker-in::-webkit-scrollbar {{ display: none; }}
    .idx-item {{ display: inline-flex; align-items: center; gap: 6px; white-space: nowrap; padding-right: 16px; border-right: 1px solid var(--rule); }}
    .idx-item:last-child {{ border-right: none; }}
    .idx-name {{ font-weight: 800; color: var(--ink); }}
    .idx-val {{ font-weight: 600; color: var(--ink-soft); }}
    .idx-up {{ color: var(--up); font-weight: 700; }}
    .idx-dn {{ color: var(--dn); font-weight: 700; }}

    /* Slide-out Drawer Menu */
    .drawer-backdrop {{ display: none; position: fixed; inset: 0; background: rgba(0, 0, 0, 0.45); z-index: 200; }}
    .drawer-backdrop.open {{ display: block; }}
    .side-drawer {{ position: fixed; top: 0; left: -300px; width: 285px; height: 100%; background: var(--paper); color: var(--ink); z-index: 210; padding: 18px; overflow-y: auto; transition: left 0.22s ease; border-right: 1px solid var(--rule); }}
    .side-drawer.open {{ left: 0; }}
    .drawer-hdr {{ display: flex; justify-content: space-between; align-items: center; padding-bottom: 12px; margin-bottom: 14px; border-bottom: 2px solid var(--rule-strong); }}
    .drawer-grp-title {{ font-size: 11px; font-weight: 800; color: var(--muted); text-transform: uppercase; letter-spacing: 0.7px; margin: 14px 0 6px 0; }}
    .drawer-links {{ list-style: none; }}
    .drawer-links li {{ border-bottom: 1px solid var(--rule); }}
    .drawer-links a {{ display: block; padding: 9px 2px; font-size: 14px; font-weight: 600; color: var(--ink); }}

    /* 5. Clean Newspaper Article Canvas (No Heavy Grey Card Box) */
    .article-wrap {{ max-width: 820px; margin: 0 auto; padding: 20px 16px 34px; }}
    .breadcrumb {{ font-size: 12px; color: var(--muted); margin-bottom: 10px; display: flex; align-items: center; gap: 6px; flex-wrap: wrap; }}
    .breadcrumb a {{ color: var(--muted); font-weight: 600; }}
    .breadcrumb a:hover {{ color: var(--accent); }}
    .kicker-row {{ display: flex; align-items: center; justify-content: space-between; gap: 10px; flex-wrap: wrap; margin-bottom: 8px; }}
    .kicker {{ font-size: 11.5px; font-weight: 800; text-transform: uppercase; letter-spacing: 0.7px; color: var(--accent); }}
    .verified-tag {{ font-size: 11.5px; font-weight: 700; color: var(--accent-green); }}
    h1.article-h1 {{ font-family: var(--serif); font-size: 29px; line-height: 1.3; font-weight: 900; color: var(--ink); margin-bottom: 12px; letter-spacing: -0.2px; }}
    .byline-bar {{ display: flex; align-items: center; justify-content: space-between; gap: 10px; flex-wrap: wrap; padding: 10px 0 12px 0; border-top: 1px solid var(--rule); border-bottom: 1px solid var(--rule); margin-bottom: 18px; font-size: 13px; color: var(--muted); }}
    .byline-bar a.author {{ color: var(--ink); font-weight: 700; text-decoration: underline; text-underline-offset: 2px; }}
    .share-wa {{ display: inline-flex; align-items: center; gap: 5px; background: #15803d; color: #ffffff !important; font-weight: 700; font-size: 12px; padding: 5px 11px; border-radius: 4px; }}
    .lead-fig {{ margin: 0 0 18px 0; }}
    .lead-fig img {{ width: 100%; height: auto; border-radius: 4px; display: block; }}
    .content {{ color: var(--ink); font-family: var(--sans); }}
    .content h2, .content h3 {{ font-family: var(--serif); color: var(--ink); }}
    .content h2 {{ border-left-color: var(--accent) !important; }}
    .content ul, .content ol {{ padding-left: 26px !important; list-style-position: outside !important; }}
    .content li {{ margin-bottom: 7px; }}
    .content .mm-table-wrap {{ width: 100% !important; overflow-x: auto !important; -webkit-overflow-scrolling: touch; margin: 16px 0 22px 0 !important; border: 1px solid #cbd5e1 !important; border-radius: 8px !important; background: var(--paper); }}
    .content table {{ width: 100% !important; min-width: 440px; border-collapse: collapse !important; margin: 0 !important; font-size: 14px !important; line-height: 1.5 !important; }}
    .content th {{ background: #111827 !important; color: #ffffff !important; padding: 10px 12px !important; border: 1px solid #334155 !important; border-bottom: 2.5px solid #b91c1c !important; text-align: left; font-weight: 700 !important; }}
    .content td {{ padding: 10px 12px !important; border: 1px solid #e2e8f0 !important; vertical-align: top; }}
    .content tbody tr:nth-child(even) td {{ background: var(--paper-alt) !important; }}
    .content a:not(.mm-langbar a) {{ color: var(--accent); }}
    .content a[style*="#0f766e"], .content a[style*="#047857"], .content a[style*="#15803d"], .content a[style*="#1d4ed8"] {{ color: var(--accent) !important; }}
    .content a:not(.mm-langbar a):hover {{ text-decoration: underline; }}
    body.dark-mode .icon-btn {{ border-color: #334155; }}
    body.dark-mode .content, body.dark-mode .content article, body.dark-mode .content p, body.dark-mode .content li, body.dark-mode .content td {{ color: var(--ink-soft) !important; }}
    body.dark-mode .content h2, body.dark-mode .content h3, body.dark-mode .content h4, body.dark-mode .content strong {{ color: var(--ink) !important; }}
    body.dark-mode .content section[style*="background:#fff"], body.dark-mode .content section[style*="background: #fff"], body.dark-mode .content section[style*="background:#f8fafc"], body.dark-mode .content section[style*="background: #f8fafc"], body.dark-mode .content div[style*="background:#fff"], body.dark-mode .content div[style*="background: #fff"], body.dark-mode .content div[style*="background:#f8fafc"], body.dark-mode .content div[style*="background: #f8fafc"], body.dark-mode .content div[style*="background:#f1f5f9"], body.dark-mode .content div[style*="background: #f1f5f9"], body.dark-mode .content p[style*="background:#f8fafc"] {{ background: var(--paper-alt) !important; border-color: var(--rule) !important; }}
    body.dark-mode .content div[style*="background:#fffafa"], body.dark-mode .content div[style*="background: #fffafa"] {{ background: #1b151a !important; border-color: #4c1d24 !important; border-left-color: #ef4444 !important; }}
    body.dark-mode .content div[style*="background:#ecfdf5"], body.dark-mode .content div[style*="background:#f0fdf4"] {{ background: #0f291e !important; border-color: #166534 !important; }}
    body.dark-mode .content div[style*="background:#fef2f2"] {{ background: #2a1215 !important; border-color: #7f1d1d !important; }}
    body.dark-mode .content div[style*="background:#eff6ff"] {{ background: #132238 !important; border-color: #1e40af !important; }}
    body.dark-mode .content div[style*="background:#fffbeb"] {{ background: #292011 !important; border-color: #92400e !important; }}
    body.dark-mode .content section[style*="background:#fff"] div[style*="background:#f8fafc"], body.dark-mode .content .mm-order-card div[style*="background:#f8fafc"], body.dark-mode .content .mm-res-card div[style*="background:#f8fafc"] {{ background: #0f141c !important; border-color: var(--rule) !important; }}
    body.dark-mode .content div[style*="color:#0f172a"], body.dark-mode .content div[style*="color: #0f172a"], body.dark-mode .content div[style*="color:#111827"], body.dark-mode .content div[style*="color:#1e293b"], body.dark-mode .content span[style*="color:#0f172a"], body.dark-mode .content span[style*="color:#1e293b"] {{ color: #f8fafc !important; }}
    body.dark-mode .content div[style*="color:#64748b"], body.dark-mode .content div[style*="color:#475569"], body.dark-mode .content span[style*="color:#64748b"] {{ color: #94a3b8 !important; }}
    body.dark-mode .content div[style*="color:#78350f"], body.dark-mode .content div[style*="color:#92400e"] {{ color: #fde68a !important; }}
    body.dark-mode .content table a, body.dark-mode .content td a, body.dark-mode .content a[style*="color:#0f172a"], body.dark-mode .content a[style*="color: #0f172a"], body.dark-mode .content a[style*="color:#111827"] {{ color: #93c5fd !important; }}
    body.dark-mode .content .mm-langbar {{ background: var(--paper-alt) !important; border-color: var(--rule) !important; }}
    body.dark-mode .content .mm-langbar a, body.dark-mode .content .mm-langbar button {{ background: #0f141c !important; color: #e2e8f0 !important; border-color: #334155 !important; }}
    body.dark-mode .content .mm-langbar span[aria-current="page"] {{ background: #ef4444 !important; border-color: #ef4444 !important; color: #ffffff !important; }}
    body.dark-mode .content svg text[fill="#0f172a"], body.dark-mode .content svg text[fill="#1e293b"] {{ fill: #f1f5f9 !important; }}
    body.dark-mode .content svg text[fill="#64748b"] {{ fill: #94a3b8 !important; }}
    body.dark-mode .content svg line[stroke="#e2e8f0"] {{ stroke: #334155 !important; }}
    body.dark-mode .content hr {{ border-top-color: var(--rule) !important; }}
    body.dark-mode .content .mm-table-wrap {{ border-color: var(--rule) !important; background: var(--paper) !important; }}
    body.dark-mode .content td {{ border-color: var(--rule) !important; background: var(--paper) !important; }}
    body.dark-mode .content tbody tr:nth-child(even) td {{ background: var(--paper-alt) !important; }}
    body.dark-mode .content table tr {{ background: transparent !important; border-color: var(--rule) !important; }}
    .wa-cta-box {{ margin-top: 24px; padding: 14px 16px; background: var(--paper-alt); border: 1px solid var(--rule); border-left: 4px solid #15803d; border-radius: 4px; display: flex; justify-content: space-between; align-items: center; gap: 12px; flex-wrap: wrap; font-size: 14px; font-weight: 600; color: var(--ink); }}
    .wa-cta-box a {{ background: #15803d; color: #ffffff !important; font-weight: 700; font-size: 13px; padding: 8px 15px; border-radius: 4px; white-space: nowrap; }}

    /* Clean Newspaper Footer */
    .news-footer {{ background: var(--paper-alt); border-top: 3px solid var(--rule-strong); margin-top: 30px; padding: 26px 16px 22px; font-size: 13px; color: var(--muted); text-align: center; }}
    .ftr-title {{ font-family: var(--serif); font-size: 19px; font-weight: 900; color: var(--ink); margin-bottom: 6px; }}
    .ftr-title span {{ color: var(--accent); }}
    .ftr-links {{ margin-top: 10px; display: flex; justify-content: center; flex-wrap: wrap; gap: 14px; }}
    .ftr-links a {{ color: var(--ink-soft); font-weight: 600; }}
    .ftr-links a:hover {{ color: var(--accent); }}

    @media (max-width: 720px) {{
      .edition-in {{ padding: 5px 12px; }}
      .mast-in {{ padding: 8px 12px; }}
      .mast-name {{ font-size: 20px; }}
      .article-wrap {{ padding: 16px 14px 28px; }}
      h1.article-h1 {{ font-size: 22px; line-height: 1.32; }}
    }}
  </style>
</head>
<body>
  <script>if (localStorage.getItem("mm_dark") === "1") {{ document.body.classList.add("dark-mode"); }}</script>
  <!-- Slide-out Navigation Drawer -->
  <div class="drawer-backdrop" id="drawer-backdrop"></div>
  <aside class="side-drawer notranslate" translate="no" id="side-drawer" aria-label="All Sections">
    <div class="drawer-hdr">
      <strong style="font-family:var(--serif);font-size:18px;">Market Munafa</strong>
      <button class="icon-btn" id="drawer-close" type="button" aria-label="Close Menu">&times;</button>
    </div>
    <div class="drawer-grp-title">Live Dashboards &amp; Tools</div>
    <ul class="drawer-links">
      <li><a href="{url_ipo_hub}">IPO Fundamental Hub</a></li>
      <li><a href="{url_live_buying}">Live Buying Tracker</a></li>
      <li><a href="{url_orders}">Corporate Order Wins Tracker</a></li>
      <li><a href="{url_results}">Quarterly Results Dashboard</a></li>
      <li><a href="{url_tools}">Free Stock Market Calculators</a></li>
    </ul>
    <div class="drawer-grp-title">News Sections</div>
    <ul class="drawer-links">
      <li><a href="{self.site_base_url}/">Top Headlines</a></li>
      <li><a href="{self.site_base_url}/?cat=MARKET%20NEWS" rel="nofollow">Market News</a></li>
      <li><a href="{self.site_base_url}/?cat=ORDER%20WINS" rel="nofollow">Order Wins</a></li>
      <li><a href="{self.site_base_url}/?cat=STOCKS%20RESULT" rel="nofollow">Quarterly Results</a></li>
      <li><a href="{self.site_base_url}/?cat=INTRADAY" rel="nofollow">Intraday &amp; Nifty Pivots</a></li>
      <li><a href="{self.site_base_url}/?cat=IPO" rel="nofollow">IPO &amp; Listings</a></li>
      <li><a href="{self.site_base_url}/?cat=BANK%20CREDIT%20CARDS" rel="nofollow">Bank / Credit Cards</a></li>
      <li><a href="{self.site_base_url}/?cat=TOP%2010%20STOCKS" rel="nofollow">Top 10 Stocks</a></li>
      <li><a href="{self.site_base_url}/?cat=DEBT%20FREE%2010%20STOCKS" rel="nofollow">Debt-Free 10 Stocks</a></li>
      <li><a href="{self.site_base_url}/?cat=GOLD" rel="nofollow">Gold Rates &amp; News</a></li>
      <li><a href="{self.site_base_url}/?cat=SILVER" rel="nofollow">Silver Rates &amp; News</a></li>
    </ul>
    <div class="drawer-grp-title">Policies</div>
    <ul class="drawer-links">
      <li><a href="{url_about}">About Us</a></li>
      <li><a href="{url_contact}">Contact</a></li>
      <li><a href="{url_privacy}">Privacy Policy</a></li>
      <li><a href="{url_disclaimer}">Disclaimer</a></li>
    </ul>
  </aside>

  <!-- 1. Edition & Language Utility Bar -->
  <div class="edition-bar notranslate" translate="no">
    <div class="edition-in">
      <div class="ed-left">
        <span id="mkt-dot" class="dot-live"></span>
        <span id="mkt-status">Markets Desk</span>
      </div>
      <div class="ed-langs" aria-label="Article Languages">
        {ed_langs_html}
      </div>
    </div>
  </div>

  <!-- 2. Crisp Newspaper Masthead -->
  <header class="masthead notranslate" translate="no">
    <div class="mast-in">
      <button class="icon-btn" id="menu-open-btn" type="button" aria-label="Open Menu">&#9776;</button>
      <a class="mast-brand" href="{self.site_base_url}/" aria-label="Market Munafa Home">
        <img src="{safe_logo}" width="30" height="30" decoding="async" alt="" />
        <span class="mast-name">Market <span>Munafa</span></span>
      </a>
      <div class="mast-right">
        <a class="icon-btn" href="{self.site_base_url}/" aria-label="Search"><svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.3" stroke-linecap="round" stroke-linejoin="round"><circle cx="11" cy="11" r="7"/><line x1="21" y1="21" x2="16.65" y2="16.65"/></svg></a>
        <button class="icon-btn" id="dark-mode-btn" type="button" aria-label="Toggle Dark Mode">&#9790;</button>
      </div>
    </div>
  </header>

  <!-- 3. Clean Horizontal Section Tabs -->
  <nav class="section-strip notranslate" translate="no" aria-label="News Sections">
    <div class="sec-nav-in">
      <a href="{self.site_base_url}/">Top News</a>
      <a href="{self.site_base_url}/?cat=MARKET%20NEWS" rel="nofollow">Market News</a>
      <a href="{self.site_base_url}/?cat=ORDER%20WINS" rel="nofollow">Order Wins</a>
      <a href="{self.site_base_url}/?cat=STOCKS%20RESULT" rel="nofollow">Results</a>
      <a href="{self.site_base_url}/?cat=INTRADAY" rel="nofollow">Nifty &amp; Intraday</a>
      <a href="{self.site_base_url}/?cat=IPO" rel="nofollow">IPO</a>
      <a href="{self.site_base_url}/?cat=BANK%20CREDIT%20CARDS" rel="nofollow">Bank / Credit Cards</a>
      <a href="{self.site_base_url}/?cat=DEBT%20FREE%2010%20STOCKS" rel="nofollow">Debt-Free</a>
      <a href="{self.site_base_url}/?cat=TOP%2010%20STOCKS" rel="nofollow">Top 10</a>
      <a href="{self.site_base_url}/?cat=GOLD" rel="nofollow">Gold</a>
      <a href="{self.site_base_url}/?cat=SILVER" rel="nofollow">Silver</a>
      <a class="sec-tool-link" href="{url_ipo_hub}">IPO Hub &#8599;</a>
      <a class="sec-tool-link" href="{url_live_buying}">Live Buying &#8599;</a>
      <a class="sec-tool-link" href="{url_orders}">Order Tracker &#8599;</a>
      <a class="sec-tool-link" href="{url_results}">Results Hub &#8599;</a>
      <a class="sec-tool-link" href="{url_tools}">Calculators &#8599;</a>
    </div>
  </nav>

  <!-- 4. Sleek Live NSE/BSE Indices Bar (Reserved Height = 0 CLS) -->
  <div class="ticker-bar notranslate" translate="no" id="mm-live-strip">
    <div class="ticker-in" id="mm-live-indices">
      <span class="idx-item"><span class="idx-name">NIFTY 50</span><span class="idx-val">--</span></span>
      <span class="idx-item"><span class="idx-name">SENSEX</span><span class="idx-val">--</span></span>
      <span class="idx-item"><span class="idx-name">BANK NIFTY</span><span class="idx-val">--</span></span>
    </div>
  </div>

  <!-- 5. Clean Newspaper Article Canvas -->
  <main class="article-wrap">
    <div class="breadcrumb notranslate" translate="no">
      <a href="{self.site_base_url}/">Home</a> &rsaquo; <a href="{cat_href}" rel="nofollow">{primary_cat}</a>
    </div>
    <div class="kicker-row">
      <a class="kicker" href="{cat_href}" rel="nofollow">{primary_cat}</a>
      <span class="verified-tag notranslate" translate="no">&#10003; {html.escape(lm['verified_badge'])}</span>
    </div>
    <h1 class="article-h1">{safe_title}</h1>
    <div class="byline-bar">
      <div>{lm['pub_label']}: <time datetime="{pub_date}">{pub_display}</time> &nbsp;&bull;&nbsp; {lm['by_label']} <a class="author" href="{url_about}">{safe_author}</a></div>
      <a class="share-wa notranslate" translate="no" href="{wa_share_href}" target="_blank" rel="noopener noreferrer">{html.escape(lm['share_wa'])}</a>
    </div>{thumb_block}
    <div class="content">
      {body_html}
    </div>{wa_box}
  </main>

  <footer class="news-footer">
    <div class="ftr-title notranslate" translate="no">Market <span>Munafa</span></div>
    <p>&copy; {pub_year} Market Munafa &bull; Independent Indian Equity News &amp; Financial Data</p>
    <div class="ftr-links">
      <a href="{url_ipo_hub}">IPO Hub</a>
      <a href="{url_live_buying}">Live Buying</a>
      <a href="{url_orders}">Order Tracker</a>
      <a href="{url_results}">Results Hub</a>
      <a href="{url_tools}">Calculators</a>
      <a href="{url_about}">About Us</a>
      <a href="{url_contact}">Contact</a>
      <a href="{url_privacy}">Privacy Policy</a>
      <a href="{url_disclaimer}">Disclaimer</a>
    </div>
  </footer>

  <script>
    (function () {{
      var dr = document.getElementById("side-drawer");
      var bd = document.getElementById("drawer-backdrop");
      function closeDr() {{ dr.classList.remove("open"); bd.classList.remove("open"); }}
      document.getElementById("menu-open-btn").addEventListener("click", function () {{ dr.classList.add("open"); bd.classList.add("open"); }});
      document.getElementById("drawer-close").addEventListener("click", closeDr);
      bd.addEventListener("click", closeDr);

      var SUN_SVG = '<svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><circle cx="12" cy="12" r="4"/><path d="M12 2v2M12 20v2M4.93 4.93l1.41 1.41M17.66 17.66l1.41 1.41M2 12h2M20 12h2M6.34 17.66l-1.41 1.41M19.07 4.93l-1.41 1.41"/></svg>';
      var MOON_SVG = '<svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><path d="M21 12.79A9 9 0 1 1 11.21 3 7 7 0 0 0 21 12.79z"/></svg>';
      var darkBtn = document.getElementById("dark-mode-btn");
      function syncDarkBtn() {{
        var isDark = document.body.classList.contains("dark-mode");
        darkBtn.innerHTML = isDark ? SUN_SVG : MOON_SVG;
        darkBtn.setAttribute("aria-pressed", isDark ? "true" : "false");
      }}
      if (localStorage.getItem("mm_dark") === "1") {{
        document.body.classList.add("dark-mode");
      }}
      syncDarkBtn();
      darkBtn.addEventListener("click", function () {{
        document.body.classList.toggle("dark-mode");
        localStorage.setItem("mm_dark", document.body.classList.contains("dark-mode") ? "1" : "0");
        syncDarkBtn();
      }});

      var istNow = new Date(new Date().toLocaleString("en-US", {{ timeZone: "Asia/Kolkata" }}));
      var day = istNow.getDay(), mins = istNow.getHours() * 60 + istNow.getMinutes();
      var isOpen = (day >= 1 && day <= 5) && (mins >= 555 && mins <= 930);
      document.getElementById("mkt-dot").classList.toggle("open", isOpen);
      document.getElementById("mkt-status").textContent = isOpen ? "Markets Live" : "Markets Desk";

      function esc(s) {{ return String(s || "").replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;"); }}
      var mmPostDeferred = false;
      function loadPostDeferred() {{
        if (mmPostDeferred) return;
        mmPostDeferred = true;
        fetch("{safe_ticker_url}")
          .then(function (r) {{ return r.ok ? r.json() : null; }})
          .then(function (data) {{
            if (!data || !Array.isArray(data.indices) || !data.indices.length) return;
            var box = document.getElementById("mm-live-indices");
            if (box) box.innerHTML = data.indices.map(function (idx) {{
              var cls = idx.isUp ? "idx-up" : "idx-dn";
              var arrow = idx.isUp ? "&#9650;" : "&#9660;";
              return '<span class="idx-item"><span class="idx-name">' + esc(idx.name) + '</span><span class="idx-val">' + esc(idx.priceStr) + '</span><span class="' + cls + '">' + arrow + ' ' + esc(idx.pctStr) + '</span></span>';
            }}).join("");
          }})
          .catch(function () {{}});
        (self.SWG_BASIC = self.SWG_BASIC || []).push(function (basicSubscriptions) {{
          basicSubscriptions.init({{
            type: "NewsArticle",
            isPartOfType: ["Product"],
            isPartOfProductId: "CAowvrvIDA:openaccess",
            clientOptions: {{ theme: "light", lang: "{lm['swg_lang']}" }},
          }});
        }});
        var swgEl = document.createElement("script");
        swgEl.async = true;
        swgEl.src = "https://news.google.com/swg/js/v1/swg-basic.js";
        document.head.appendChild(swgEl);
        var gaId = "{safe_ga_id}";
        if (gaId) {{
          var gEl = document.createElement("script");
          gEl.async = true;
          gEl.src = "https://www.googletagmanager.com/gtag/js?id=" + gaId;
          document.head.appendChild(gEl);
          window.dataLayer = window.dataLayer || [];
          window.gtag = function () {{ window.dataLayer.push(arguments); }};
          window.gtag("js", new Date());
          window.gtag("config", gaId);
        }}
      }}
      window.addEventListener("load", function () {{
        if ("requestIdleCallback" in window) requestIdleCallback(loadPostDeferred, {{ timeout: 1800 }});
        else setTimeout(loadPostDeferred, 1000);
      }});
      ["pointerdown", "keydown", "scroll"].forEach(function (ev) {{
        window.addEventListener(ev, loadPostDeferred, {{ once: true, passive: true }});
      }});
      if (!window.__MM_GT_ENGINE_INIT__) {{
        window.__MM_GT_ENGINE_INIT__ = true;
        var SRC_LANG = "{lc_src}";
        var INC_LANGS = "gu,mr,bn,ta,te,kn,ml,ur,pa,or,as,ne,gom,mai,doi,sa,sd,bho,mni-Mtei,lus,ar,es,fr,de,ja,zh-CN,ko,ru,pt,id,tr,th,vi,sw";
        var gtLoaded = false, pendingTarget = "";
        function setCookieAll(v) {{
          var exp = v ? "" : "; expires=Thu, 01 Jan 1970 00:00:00 GMT";
          document.cookie = "googtrans=" + v + exp + "; path=/";
          var h = location.hostname || "";
          if (h && h.indexOf(".") !== -1) {{
            document.cookie = "googtrans=" + v + exp + "; path=/; domain=" + h;
            var ps = h.split(".");
            if (ps.length >= 2) document.cookie = "googtrans=" + v + exp + "; path=/; domain=." + ps.slice(-2).join(".");
          }}
        }}
        function getGtLang() {{
          var m = document.cookie.match(/(?:^|;\s*)googtrans=\/[^\/]+\/([^;\s]+)/);
          return m ? decodeURIComponent(m[1]) : "";
        }}
        function applyCombo(t, tries) {{
          var c = document.querySelector("#mm_gt_host select.goog-te-combo, select.goog-te-combo");
          if (c) {{ c.value = t; c.dispatchEvent(new Event("change", {{ bubbles: true }})); return; }}
          if (tries > 0) setTimeout(function () {{ applyCombo(t, tries - 1); }}, 250);
        }}
        window.mmGtInit = function () {{
          if (window.google && google.translate && google.translate.TranslateElement) {{
            var host = document.getElementById("mm_gt_host");
            if (!host) {{
              host = document.createElement("div"); host.id = "mm_gt_host"; host.className = "notranslate";
              host.setAttribute("translate", "no"); host.style.cssText = "display:none !important;position:absolute;left:-9999px;";
              document.body.appendChild(host);
            }}
            new google.translate.TranslateElement({{ pageLanguage: SRC_LANG, includedLanguages: INC_LANGS, autoDisplay: false }}, "mm_gt_host");
            if (pendingTarget) {{ var t = pendingTarget; pendingTarget = ""; applyCombo(t, 28); }}
          }}
        }};
        window.mmClearGtCookie = function () {{ setCookieAll(""); }};
        window.mmResetOriginalLang = function () {{
          setCookieAll("");
          if (document.documentElement.classList.contains("translated-ltr") || document.documentElement.classList.contains("translated-rtl")) location.reload();
        }};
        window.mmTranslateTo = function (t) {{
          if (!t || t === SRC_LANG) {{ window.mmResetOriginalLang(); return; }}
          setCookieAll("/" + SRC_LANG + "/" + t);
          var sel = document.getElementById("mm-top-gt-select");
          if (sel) sel.value = t;
          var c = document.querySelector("#mm_gt_host select.goog-te-combo, select.goog-te-combo");
          if (c) applyCombo(t, 10);
          else {{
            pendingTarget = t;
            if (!gtLoaded) {{ gtLoaded = true; var s = document.createElement("script"); s.src = "https://translate.google.com/translate_a/element.js?cb=mmGtInit"; s.async = true; document.head.appendChild(s); }}
          }}
        }};
        var curGt = getGtLang();
        if (curGt && curGt !== SRC_LANG) window.mmTranslateTo(curGt);
      }}
    }})();
  </script>
</body>
</html>
"""

    def _normalize_post_entry(self, raw_item: dict) -> dict:
        thumb_val = raw_item.get("thumb") or raw_item.get("thumbnail") or ""
        desc_val = raw_item.get("excerpt") or raw_item.get("description") or ""
        normalized = dict(raw_item)
        normalized["thumb"] = thumb_val
        normalized["thumbnail"] = thumb_val
        if raw_item.get("thumb_sm"):
            normalized["thumb_sm"] = str(raw_item.get("thumb_sm") or "").strip()
        normalized["excerpt"] = desc_val
        normalized["description"] = desc_val
        return normalized

    def _dedup_post_list(self, raw_items: list[dict], exclude_urls: set[str] | None = None) -> list[dict]:
        merged = []
        seen_urls = set()
        excl = exclude_urls or set()
        for raw_item in raw_items:
            if not isinstance(raw_item, dict):
                continue
            u_key = self._normalize_url_key(raw_item.get("url", ""))
            if not u_key or u_key in seen_urls or u_key in excl:
                continue
            seen_urls.add(u_key)
            merged.append(self._normalize_post_entry(raw_item))
        return merged

    @staticmethod
    def _clean_xml_text(text: str) -> str:
        """Removes any illegal XML 1.0 control characters so rss.xml is always 100% valid XML."""
        cleaned = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]", "", str(text or ""))
        return re.sub(r"\s+", " ", cleaned).strip()

    def _build_rss_xml_bytes(self, posts_list: list[dict], limit: int = RSS_MAX_ITEMS) -> bytes | None:
        """
        Generates a 100% valid, Google Discover & Search Console friendly RSS 2.0 feed (`rss.xml`)
        with 1280x720 media:content thumbnails and WebSub (PubSubHubbub) hub link.
        Validated via ElementTree before returning so malformed data can NEVER break publishing.
        """
        try:
            now_ist = datetime.datetime.now(IST_TZ)
            now_rfc = format_datetime(now_ist)
            feed_url = f"{self.site_base_url}/{RSS_FEED_PATH}"
            quote_map = {'"': "&quot;"}
            items_xml = []
            seen_links = set()

            for p in (posts_list or []):
                if not isinstance(p, dict):
                    continue
                raw_url = str(p.get("url") or "").strip()
                if not raw_url:
                    continue
                raw_url = self._canonicalize_public_url(raw_url)
                if not raw_url or self._is_junk_or_expired_sitemap_url(raw_url):
                    continue
                norm_u = self._normalize_url_key(raw_url)
                if norm_u in seen_links:
                    continue
                seen_links.add(norm_u)

                title_txt = self._clean_xml_text(p.get("title") or "")
                if not title_txt:
                    continue
                desc_txt = self._clean_xml_text(p.get("excerpt") or p.get("description") or title_txt)[:300]
                cat_txt = self._clean_xml_text(p.get("category") or ((p.get("labels") or ["MARKET NEWS"])[0]))
                thumb_u = str(p.get("thumb") or p.get("thumbnail") or "").strip()
                if thumb_u.startswith("/"):
                    thumb_u = f"{self.site_base_url}{thumb_u}"

                iso_dt = str(p.get("iso_date") or p.get("published") or "").strip()
                pub_rfc = now_rfc
                if iso_dt:
                    try:
                        parsed_dt = datetime.datetime.fromisoformat(iso_dt.replace("Z", "+00:00"))
                        if parsed_dt.tzinfo is None:
                            parsed_dt = parsed_dt.replace(tzinfo=IST_TZ)
                        pub_rfc = format_datetime(parsed_dt.astimezone(IST_TZ))
                    except Exception:
                        pub_rfc = now_rfc

                esc_url = xml_escape(raw_url, quote_map)
                esc_thumb = xml_escape(thumb_u, quote_map) if thumb_u.startswith("http") else ""
                cat_tag = f"      <category>{xml_escape(cat_txt)}</category>\n" if cat_txt else ""
                media_tag = (
                    f'      <media:content url="{esc_thumb}" medium="image" width="1280" height="720" />\n'
                    if esc_thumb else ""
                )
                items_xml.append(
                    "    <item>\n"
                    f"      <title>{xml_escape(title_txt)}</title>\n"
                    f"      <link>{esc_url}</link>\n"
                    f'      <guid isPermaLink="true">{esc_url}</guid>\n'
                    f"      <pubDate>{pub_rfc}</pubDate>\n"
                    f"{cat_tag}"
                    f"      <description>{xml_escape(desc_txt)}</description>\n"
                    f"{media_tag}"
                    "    </item>"
                )
                if len(items_xml) >= limit:
                    break

            esc_feed_url = xml_escape(feed_url, quote_map)
            esc_hub_url = xml_escape(WEBSUB_HUB_URL, quote_map) if WEBSUB_HUB_URL else ""
            hub_tag = f'    <atom:link href="{esc_hub_url}" rel="hub" />\n' if esc_hub_url else ""
            rss_str = (
                '<?xml version="1.0" encoding="UTF-8"?>\n'
                '<rss version="2.0" xmlns:atom="http://www.w3.org/2005/Atom" xmlns:media="http://search.yahoo.com/mrss/">\n'
                "  <channel>\n"
                "    <title>Market Munafa</title>\n"
                f"    <link>{xml_escape(self.site_base_url)}/</link>\n"
                "    <description>Indian Stock Market, NSE/BSE Order Wins, Quarterly Results, Intraday Pivots &amp; IPO News</description>\n"
                "    <language>en-in</language>\n"
                f"    <lastBuildDate>{now_rfc}</lastBuildDate>\n"
                f'    <atom:link href="{esc_feed_url}" rel="self" type="application/rss+xml" />\n'
                f"{hub_tag}"
                + "\n".join(items_xml)
                + ("\n" if items_xml else "")
                + "  </channel>\n"
                "</rss>\n"
            )
            rss_bytes = rss_str.encode("utf-8")
            # Strict self-validation so invalid XML can NEVER be committed to GitHub
            ET.fromstring(rss_bytes)
            return rss_bytes
        except Exception as exc:
            print(f"⚠️ RSS generation warning (skipped safely without affecting publish): {exc}")
            return None

    def _ping_websub_hub(self, feed_url: str | None = None) -> None:
        """Non-blocking, failure-safe Google WebSub ping so Googlebot discovers new posts within minutes."""
        if not ENABLE_WEBSUB_PING or not WEBSUB_HUB_URL:
            return
        target_feed = (feed_url or f"{self.site_base_url}/{RSS_FEED_PATH}").strip()
        try:
            requests.post(
                WEBSUB_HUB_URL,
                data={"hub.mode": "publish", "hub.url": target_feed},
                timeout=6,
            )
        except Exception:
            pass

    def _ping_indexnow(self, urls: list[str] | None) -> bool:
        """Non-blocking, failure-safe IndexNow ping for Bing, Yandex, Seznam & Naver."""
        if not ENABLE_INDEXNOW_PING or not INDEXNOW_KEY:
            return False
        host = re.sub(r"^https?://", "", self.site_base_url, flags=re.IGNORECASE).split("/")[0].strip()
        clean_urls = [
            str(u).strip()
            for u in dict.fromkeys(urls or [])
            if str(u).strip().startswith(self.site_base_url)
        ]
        if not clean_urls:
            return False
        payload = {
            "host": host,
            "key": INDEXNOW_KEY,
            "keyLocation": f"{self.site_base_url}/{INDEXNOW_KEY}.txt",
            "urlList": clean_urls[:10000],
        }
        try:
            r = requests.post(
                INDEXNOW_ENDPOINT,
                json=payload,
                headers={"Content-Type": "application/json; charset=utf-8"},
                timeout=12,
            )
            print(f"   ℹ️ IndexNow ping: HTTP {r.status_code} ({len(clean_urls)} URL(s))")
            return r.status_code in (200, 202)
        except Exception as exc:
            print(f"   ⚠️ IndexNow ping warning (publish unaffected): {exc}")
            return False


    def _build_updated_home_index_bytes(self, page1_posts: list[dict]) -> bytes | None:
        """
        AUTO-SSR HOMEPAGE LCP BOOSTER:
        Injects the latest Lead Hero Story (with <link rel="preload" as="image"> + full <img> + <h1>)
        and top 15 Breaking News rows directly into `index.html` markers so browsers discover & paint
        the LCP hero image on frame 1 (0 JS/JSON waterfall delay -> Mobile PageSpeed 90+!).
        100% failure-safe: returns None silently if `index.html` has no SSR markers yet.
        """
        try:
            if not page1_posts or not isinstance(page1_posts, list):
                return None
            raw_home = self._read_text_file("index.html", default="")
            if not raw_home or "<!-- MM_HERO_SSR_START -->" not in raw_home or "<!-- MM_HERO_SSR_END -->" not in raw_home:
                return None

            lead = page1_posts[0] if isinstance(page1_posts[0], dict) else None
            if not lead:
                return None

            lead_url = self._canonicalize_public_url(str(lead.get("url") or "").strip()) or f"{self.site_base_url}/"
            lead_title = str(lead.get("title") or "Market Munafa").strip()
            lead_excerpt = str(lead.get("excerpt") or lead.get("description") or "").strip()
            lead_thumb = str(lead.get("thumb") or lead.get("thumbnail") or "").strip()
            if lead_thumb.startswith("/"):
                lead_thumb = f"{self.site_base_url}{lead_thumb}"
            lead_thumb_sm = str(lead.get("thumb_sm") or "").strip()
            if lead_thumb_sm.startswith("/"):
                lead_thumb_sm = f"{self.site_base_url}{lead_thumb_sm}"
            hero_primary = lead_thumb_sm or lead_thumb
            lead_date = str(lead.get("date") or (str(lead.get("iso_date") or "")[:10])).strip()
            raw_labels = lead.get("labels") if isinstance(lead.get("labels"), list) and lead.get("labels") else [lead.get("category") or "MARKET NEWS"]
            lead_cat = str(raw_labels[0] or "MARKET NEWS").strip()
            cat_js_safe = html.escape(lead_cat.replace("'", ""), quote=True)

            esc_u = html.escape(lead_url, quote=True)
            esc_t = html.escape(lead_title, quote=True)
            esc_ex = html.escape(lead_excerpt, quote=True)
            esc_th = html.escape(lead_thumb, quote=True)
            esc_th_sm = html.escape(hero_primary, quote=True)
            esc_dt = html.escape(lead_date, quote=True)
            esc_cat = html.escape(lead_cat, quote=True)

            has_resp_sm = bool(lead_thumb_sm and lead_thumb and lead_thumb_sm != lead_thumb)
            if has_resp_sm:
                preload_snip = (
                    f'<link rel="preload" as="image" href="{esc_th_sm}" '
                    f'imagesrcset="{esc_th_sm} 640w, {esc_th} 1280w" '
                    f'imagesizes="(max-width: 760px) 94vw, 620px" fetchpriority="high" />'
                )
                img_snip = (
                    f'<a class="lead-photo" href="{esc_u}" aria-label="{esc_t}">'
                    f'<img width="1280" height="720" fetchpriority="high" loading="eager" decoding="async" '
                    f'src="{esc_th_sm}" srcset="{esc_th_sm} 640w, {esc_th} 1280w" '
                    f'sizes="(max-width: 760px) 94vw, 620px" alt="{esc_t}" /></a>'
                )
            else:
                preload_snip = (
                    f'<link rel="preload" as="image" href="{esc_th}" fetchpriority="high" />'
                    if lead_thumb.startswith("http") else ""
                )
                img_snip = (
                    f'<a class="lead-photo" href="{esc_u}" aria-label="{esc_t}">'
                    f'<img width="1280" height="720" fetchpriority="high" loading="eager" decoding="async" src="{esc_th}" alt="{esc_t}" />'
                    f'</a>'
                    if lead_thumb.startswith("http") else '<div class="lead-photo" aria-hidden="true"></div>'
                )
            hero_snip = (
                f'\n          <div data-ssr-url="{esc_u}">'
                f'{img_snip}'
                f'<button type="button" class="kicker" onclick="selectCategory(\'{cat_js_safe}\')">{esc_cat}</button>'
                f'<h1 class="lead-h1"><a href="{esc_u}">{esc_t}</a></h1>'
                f'<p class="lead-deck">{esc_ex}</p>'
                f'<div class="byline">{esc_dt} &bull; Market Munafa Desk</div>'
                f'</div>\n          '
            )

            cat_disp_map = {
                "MARKET NEWS": "Market News",
                "BANK CREDIT CARDS": "Bank / Credit Cards",
                "BANK / CREDIT CARDS": "Bank / Credit Cards",
                "ORDER WINS": "Order Wins",
                "STOCKS RESULT": "Quarterly Results",
                "INTRADAY": "Nifty & Intraday",
                "DEBT FREE 10 STOCKS": "Debt-Free 10 Stocks",
                "TOP 10 STOCKS": "Top 10 Stocks",
                "IPO": "IPO Desk",
                "GOLD": "Gold",
                "SILVER": "Silver",
            }
            bn_rows = []
            for idx, item in enumerate(page1_posts[:15], 1):
                if not isinstance(item, dict) or not item.get("title"):
                    continue
                bu = html.escape(self._canonicalize_public_url(str(item.get("url") or "#")), quote=True)
                bt = html.escape(str(item.get("title") or "").strip(), quote=True)
                b_lbls = item.get("labels") if isinstance(item.get("labels"), list) and item.get("labels") else [item.get("category") or "MARKET NEWS"]
                bc_raw = str(b_lbls[0] or "MARKET NEWS").strip()
                bc = html.escape(cat_disp_map.get(bc_raw.upper(), bc_raw), quote=True)
                bd = html.escape(str(item.get("date") or (str(item.get("iso_date") or "")[:10])).strip(), quote=True)
                ntag = '<span class="bn-new-tag">NEW</span>' if idx <= 3 else ""
                mob_meta = f"{bc} &bull; {bd}" if bd else bc
                bn_rows.append(
                    f'<tr><td class="bn-col-no">{idx}.</td>'
                    f'<td class="bn-col-title"><a class="bn-link" href="{bu}">{bt}</a>{ntag}'
                    f'<div class="bn-mob-meta">{mob_meta}</div></td>'
                    f'<td class="bn-col-meta"><span class="bn-cat-pill">{bc}</span>{bd}</td></tr>'
                )
            bn_snip = "\n            " + "\n            ".join(bn_rows) + "\n            " if bn_rows else ""

            updated = raw_home
            if "<!-- MM_HERO_PRELOAD_START -->" in updated and "<!-- MM_HERO_PRELOAD_END -->" in updated:
                updated = re.sub(
                    r"<!-- MM_HERO_PRELOAD_START -->.*?<!-- MM_HERO_PRELOAD_END -->",
                    lambda _m: f"<!-- MM_HERO_PRELOAD_START -->{preload_snip}<!-- MM_HERO_PRELOAD_END -->",
                    updated,
                    count=1,
                    flags=re.DOTALL,
                )
            updated = re.sub(
                r"<!-- MM_HERO_SSR_START -->.*?<!-- MM_HERO_SSR_END -->",
                lambda _m: f"<!-- MM_HERO_SSR_START -->{hero_snip}<!-- MM_HERO_SSR_END -->",
                updated,
                count=1,
                flags=re.DOTALL,
            )
            if bn_snip and "<!-- MM_BN_SSR_START -->" in updated and "<!-- MM_BN_SSR_END -->" in updated:
                updated = re.sub(
                    r"<!-- MM_BN_SSR_START -->.*?<!-- MM_BN_SSR_END -->",
                    lambda _m: f"<!-- MM_BN_SSR_START -->{bn_snip}<!-- MM_BN_SSR_END -->",
                    updated,
                    count=1,
                    flags=re.DOTALL,
                )
            if updated == raw_home:
                return None
            return updated.encode("utf-8")
        except Exception as exc:
            print(f"   ⚠️ Homepage SSR update skipped safely (publish unaffected): {exc}")
            return None

    def _build_paginated_index_files(
        self,
        post_entry: dict,
        page_size: int = INDEX_PAGE_SIZE,
        max_archive_pages: int = MAX_ARCHIVE_PAGES,
        remove_urls: list[str] | None = None,
        preloaded_primary: list[dict] | None = None,
    ) -> dict[str, bytes]:
        """
        ઓટોમેટિક આર્કાઇવ પેજિનેશન:
        - તાજી `page_size` (ડિફોલ્ટ 150) પોસ્ટ્સ `posts/index.json` અને `posts.json` માં રહે છે.
        - જ્યારે લિમિટ ફુલ થાય ત્યારે જૂની પોસ્ટ્સ ગાયબ થવાને બદલે આપમેળે `posts/page-2.json`, `posts/page-3.json` માં શિફ્ટ થાય છે.
        - `posts/meta.json` માં `total_pages` અને `page_size` સેવ થાય છે જેથી હોમપેજ પર Load More બટન સ્મૂધ ચાલે.
        """
        primary_items = preloaded_primary if preloaded_primary is not None else self._read_json_list(PRIMARY_INDEX_PATH)
        backup_items = self._read_json_list(BACKUP_INDEX_PATH)
        meta_old = self._read_json_dict(INDEX_META_PATH)
        existing_total_pages = max(1, int(meta_old.get("total_pages") or 1))
        excl_keys = {self._normalize_url_key(u) for u in (remove_urls or []) if u}

        page1_merged = self._dedup_post_list([post_entry] + primary_items + backup_items, exclude_urls=excl_keys)
        page1_slice = page1_merged[:page_size]
        overflow = page1_merged[page_size:]

        files_out: dict[str, bytes] = {}
        p1_bytes = json.dumps(page1_slice, ensure_ascii=False, indent=2).encode("utf-8")
        files_out[PRIMARY_INDEX_PATH] = p1_bytes
        files_out[BACKUP_INDEX_PATH] = p1_bytes

        new_total_pages = existing_total_pages
        page_no = 2
        while overflow and page_no <= max_archive_pages:
            arch_path = f"posts/page-{page_no}.json"
            existing_arch = self._read_json_list(arch_path)
            combined_arch = self._dedup_post_list(overflow + existing_arch, exclude_urls=excl_keys)
            page_slice = combined_arch[:page_size]
            overflow = combined_arch[page_size:]
            files_out[arch_path] = json.dumps(page_slice, ensure_ascii=False, indent=2).encode("utf-8")
            new_total_pages = max(new_total_pages, page_no)
            page_no += 1

        meta_obj = {
            "page_size": page_size,
            "total_pages": new_total_pages,
            "page1_count": len(page1_slice),
            "updated_at": datetime.datetime.now(IST_TZ).isoformat(timespec="seconds"),
        }
        files_out[INDEX_META_PATH] = json.dumps(meta_obj, ensure_ascii=False, indent=2).encode("utf-8")
        rss_bytes = self._build_rss_xml_bytes(page1_slice, limit=RSS_MAX_ITEMS)
        if rss_bytes:
            files_out[RSS_FEED_PATH] = rss_bytes
        home_ssr_bytes = self._build_updated_home_index_bytes(page1_slice)
        if home_ssr_bytes:
            files_out["index.html"] = home_ssr_bytes
        return files_out

    def _build_merged_index_bytes(self, post_entry: dict, max_items: int = INDEX_PAGE_SIZE) -> bytes:
        primary_items = self._read_json_list(PRIMARY_INDEX_PATH)
        backup_items = self._read_json_list(BACKUP_INDEX_PATH)
        merged = self._dedup_post_list([post_entry] + primary_items + backup_items)
        return json.dumps(merged[:max_items], ensure_ascii=False, indent=2).encode("utf-8")

    def _build_updated_sitemap_bytes(
        self,
        urls: list[str],
        lastmod: str | None = None,
        remove_urls: list[str] | None = None,
    ) -> bytes:
        """
        SELF-HEALING CANONICAL SITEMAP BUILDER:
          - Normalizes ALL existing `<url>` entries (non-www + clean URLs without `.html`).
          - Deduplicates `/slug` vs `/slug.html` so Google NEVER sees duplicate URLs.
          - Strips junk (`?cat=`, `index.json`, `ipo-upload`) & expired intraday pivot URLs (>2 days old).
          - Ensures all core pages including `/ipo-fundamental`, `/orders`, `/results`, `/tools`, `/about` stay present.
        """
        now_ist = datetime.datetime.now(IST_TZ)
        today = lastmod or now_ist.strftime("%Y-%m-%d")
        today_d = now_ist.date()

        core_urls = [
            (f"{self.site_base_url}/", "1.0"),
            (self._static_page_url("ipo-fundamental"), "0.9"),
            (self._static_page_url("live-buying"), "0.9"),
            (self._static_page_url("orders"), "0.8"),
            (self._static_page_url("results"), "0.8"),
            (self._static_page_url("tools"), "0.8"),
            (self._static_page_url("about"), "0.7"),
            (self._static_page_url("contact"), "0.7"),
            (self._static_page_url("privacy"), "0.5"),
            (self._static_page_url("disclaimer"), "0.5"),
        ]

        entries_by_key: dict[str, dict] = {}
        ordered_keys: list[str] = []
        removed_keys = {self._normalize_url_key(u) for u in (remove_urls or []) if u}

        def _upsert_entry(raw_u: str, lm_str: str, prio: str, overwrite_lastmod: bool = False):
            canon_u = self._canonicalize_public_url(raw_u)
            if not canon_u or self._is_junk_or_expired_sitemap_url(canon_u, lm_str, today_date=today_d):
                return
            k = self._normalize_url_key(canon_u)
            if not k or (not overwrite_lastmod and k in removed_keys):
                return
            lm_clean = str(lm_str or today).strip()[:10] or today
            if k not in entries_by_key:
                entries_by_key[k] = {"loc": canon_u, "lastmod": lm_clean, "priority": prio}
                ordered_keys.append(k)
            else:
                cur = entries_by_key[k]
                cur["loc"] = canon_u
                if overwrite_lastmod or lm_clean > cur["lastmod"]:
                    cur["lastmod"] = lm_clean
                if float(prio) > float(cur["priority"]):
                    cur["priority"] = prio

        # 1. Core static pages first
        for cu, cp in core_urls:
            _upsert_entry(cu, today, cp, overwrite_lastmod=False)

        # 2. Parse, canonicalize & prune ALL existing entries in sitemap.xml
        xml_text = self._read_text_file("sitemap.xml", default="")
        for blk in re.findall(r"<url>(.*?)</url>", xml_text, flags=re.DOTALL):
            loc_m = re.search(r"<loc>(.*?)</loc>", blk, flags=re.DOTALL)
            if not loc_m:
                continue
            raw_loc = html.unescape(loc_m.group(1).strip())
            lm_m = re.search(r"<lastmod>(.*?)</lastmod>", blk, flags=re.DOTALL)
            pr_m = re.search(r"<priority>(.*?)</priority>", blk, flags=re.DOTALL)
            lm_val = lm_m.group(1).strip()[:10] if lm_m else today
            pr_val = pr_m.group(1).strip() if pr_m else "0.8"
            try:
                float(pr_val)
            except Exception:
                pr_val = "0.8"
            _upsert_entry(raw_loc, lm_val, pr_val, overwrite_lastmod=False)

        # 3. Upsert brand-new URLs from this publish
        for u in (urls or []):
            if u:
                _upsert_entry(u, today, "0.8", overwrite_lastmod=True)

        blocks = []
        for k in ordered_keys:
            e = entries_by_key[k]
            blocks.append(
                f"  <url>\n"
                f"    <loc>{xml_escape(e['loc'])}</loc>\n"
                f"    <lastmod>{xml_escape(e['lastmod'])}</lastmod>\n"
                f"    <priority>{xml_escape(e['priority'])}</priority>\n"
                f"  </url>"
            )

        out_xml = (
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
            + "\n".join(blocks)
            + "\n</urlset>\n"
        )
        out_bytes = out_xml.encode("utf-8")
        ET.fromstring(out_bytes)
        return out_bytes

    def _build_updated_news_sitemap_bytes(
        self,
        new_items: list[dict],
        pub_dt: datetime.datetime | None = None,
        remove_urls: list[str] | None = None,
    ) -> bytes:
        now_ist = pub_dt or datetime.datetime.now(IST_TZ)
        cutoff = now_ist - datetime.timedelta(hours=48)
        pub_iso = now_ist.isoformat(timespec="seconds")
        new_keys = {self._normalize_url_key(it.get("url", "")) for it in new_items if it.get("url")}
        new_keys.update(self._normalize_url_key(u) for u in (remove_urls or []) if u)
        existing_xml = self._read_text_file("news-sitemap.xml", default="")
        existing_xml = re.sub(r"https?://[a-zA-Z0-9.-]*workers\.dev", self.site_base_url, existing_xml)
        entries = []
        url_blocks = re.findall(r"<url>(.*?)</url>", existing_xml, flags=re.DOTALL)
        for blk in url_blocks:
            loc_m = re.search(r"<loc>(.*?)</loc>", blk, flags=re.DOTALL)
            dt_m = re.search(r"<news:publication_date>(.*?)</news:publication_date>", blk, flags=re.DOTALL)
            ttl_m = re.search(r"<news:title>(.*?)</news:title>", blk, flags=re.DOTALL)
            lang_m = re.search(r"<news:language>(.*?)</news:language>", blk, flags=re.DOTALL)
            if not (loc_m and dt_m and ttl_m):
                continue
            raw_loc_ns = html.unescape(loc_m.group(1).strip())
            canon_loc_ns = self._canonicalize_public_url(raw_loc_ns)
            if not canon_loc_ns or self._is_junk_or_expired_sitemap_url(canon_loc_ns):
                continue
            loc_val = xml_escape(canon_loc_ns)
            dt_val = dt_m.group(1).strip()
            if self._normalize_url_key(canon_loc_ns) in new_keys:
                continue
            try:
                parsed_dt = datetime.datetime.fromisoformat(dt_val)
                if parsed_dt.tzinfo is None:
                    parsed_dt = parsed_dt.replace(tzinfo=IST_TZ)
                if parsed_dt >= cutoff:
                    entries.append({
                        "loc": loc_val,
                        "date": dt_val,
                        "title": ttl_m.group(1).strip(),
                        "lang": (lang_m.group(1).strip() if lang_m else "en"),
                    })
            except Exception:
                continue
        fresh_entries = []
        for it in new_items:
            u = self._canonicalize_public_url(str(it.get("url") or "").strip())
            t = str(it.get("title") or "").strip()
            lg = str(it.get("language") or "en").strip()
            if not u or not t:
                continue
            fresh_entries.append({
                "loc": xml_escape(u),
                "date": pub_iso,
                "title": xml_escape(t),
                "lang": lg,
            })
        entries = (fresh_entries + entries)[:500]
        blocks = []
        for e in entries:
            blocks.append(
                f"  <url>\n"
                f"    <loc>{e['loc']}</loc>\n"
                f"    <news:news>\n"
                f"      <news:publication>\n"
                f"        <news:name>Market Munafa</news:name>\n"
                f"        <news:language>{e['lang']}</news:language>\n"
                f"      </news:publication>\n"
                f"      <news:publication_date>{e['date']}</news:publication_date>\n"
                f"      <news:title>{e['title']}</news:title>\n"
                f"    </news:news>\n"
                f"  </url>"
            )
        news_xml = (
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9"\n'
            '        xmlns:news="http://www.google.com/schemas/sitemap-news/0.9">\n'
            + "\n".join(blocks)
            + "\n</urlset>\n"
        )
        return news_xml.encode("utf-8")

    def update_posts_index(self, post_entry: dict, max_items: int = INDEX_PAGE_SIZE) -> None:
        def _do_update():
            idx_files = self._build_paginated_index_files(post_entry, page_size=max_items)
            self._commit_files_atomic(
                idx_files,
                f"Update paginated posts index: {post_entry.get('slug', 'post')}",
            )
        self._run_with_conflict_retry(_do_update)

    def upsert_order_tracker_entry(self, order_entry: dict, max_items: int = 1000) -> None:
        def _norm_comp(s: str) -> str:
            s = re.sub(r"\b(limited|ltd|india|ind|private|pvt|corporation|corp)\b", "", str(s or "").lower())
            return re.sub(r"[^a-z0-9]+", " ", s).strip()

        def _safe_round_val(val) -> int:
            try:
                return round(float(val or 0))
            except Exception:
                return 0

        def _do_update():
            existing = self._read_json_list(ORDERS_DATA_PATH)
            merged = []
            seen_urls = set()
            seen_fps = set()
            for raw in [order_entry] + existing:
                if not isinstance(raw, dict) or not raw.get("company_name"):
                    continue
                u_key = self._normalize_url_key(raw.get("article_url", ""))
                c_key = _norm_comp(raw.get("company_name", ""))
                val_round = _safe_round_val(raw.get("order_value_cr"))
                day_key = str(raw.get("iso_date") or "")[:10]
                fp = f"{c_key}|{val_round}|{day_key}"
                if u_key and u_key in seen_urls:
                    continue
                if val_round > 0 and fp in seen_fps:
                    continue
                if u_key:
                    seen_urls.add(u_key)
                if val_round > 0:
                    seen_fps.add(fp)
                merged.append(raw)
            merged.sort(key=lambda x: str(x.get("iso_date") or ""), reverse=True)
            encoded = json.dumps(merged[:max_items], ensure_ascii=False, indent=2).encode("utf-8")
            self._put_file(
                ORDERS_DATA_PATH,
                encoded,
                f"Update {ORDERS_DATA_PATH}: {str(order_entry.get('company_name', 'order'))[:40]}",
            )
        self._run_with_conflict_retry(_do_update)

    def update_sitemap(self, new_url: str, lastmod: str | None = None) -> None:
        def _do_update():
            xml_bytes = self._build_updated_sitemap_bytes([new_url], lastmod=lastmod)
            self._put_file("sitemap.xml", xml_bytes, f"Update sitemap.xml with {new_url}")
        self._run_with_conflict_retry(_do_update)

    def update_news_sitemap(
        self,
        new_url: str,
        title: str,
        pub_dt: datetime.datetime | None = None,
        language: str = "en",
    ) -> None:
        def _do_update():
            xml_bytes = self._build_updated_news_sitemap_bytes(
                [{"url": new_url, "title": title, "language": language}],
                pub_dt=pub_dt,
            )
            self._put_file("news-sitemap.xml", xml_bytes, f"Update Google News sitemap: {title[:55]}")
        self._run_with_conflict_retry(_do_update)

    @staticmethod
    def _encode_responsive_webp(raw_img_bytes: bytes, target_w: int = 640, target_h: int = 360, max_kb: int = 20) -> bytes | None:
        """Converts any JPEG/PNG/WebP image into a crisp mobile/card WebP (default 640x360 <= 20 KB)."""
        if not raw_img_bytes or _PILImage is None:
            return None
        try:
            im = _PILImage.open(io.BytesIO(raw_img_bytes))
            if im.mode not in ("RGB", "RGBA"):
                im = im.convert("RGB")
            elif im.mode == "RGBA" and target_w > 128:
                bg = _PILImage.new("RGB", im.size, (15, 23, 42))
                bg.paste(im, mask=im.split()[3])
                im = bg
            if im.width > target_w or im.height > target_h:
                im.thumbnail((target_w, target_h), _PILImage.Resampling.LANCZOS)
            max_b = max(6, int(max_kb)) * 1024
            best = b""
            for q in (72, 66, 60, 54, 48, 42):
                buf = io.BytesIO()
                im.save(buf, format="WEBP", quality=q, method=6)
                best = buf.getvalue()
                if len(best) <= max_b:
                    break
            return best or None
        except Exception:
            return None

    @staticmethod
    def _optimize_full_thumb_bytes(raw_img_bytes: bytes, ext: str = "jpg", max_kb: int = 72) -> tuple[bytes, str]:
        """Shrinks oversized PNGs or heavy JPEGs (>85 KB) into crisp 1280x720 progressive JPEG <= 72 KB."""
        if not raw_img_bytes or _PILImage is None:
            return raw_img_bytes, ext
        ext_l = (ext or "jpg").lstrip(".").lower()
        if ext_l == "webp" and len(raw_img_bytes) <= max_kb * 1024:
            return raw_img_bytes, ext_l
        if ext_l in ("jpg", "jpeg") and len(raw_img_bytes) <= (max_kb + 12) * 1024:
            return raw_img_bytes, "jpg"
        try:
            im = _PILImage.open(io.BytesIO(raw_img_bytes))
            if im.mode != "RGB":
                if im.mode == "RGBA":
                    bg = _PILImage.new("RGB", im.size, (15, 23, 42))
                    bg.paste(im, mask=im.split()[3])
                    im = bg
                else:
                    im = im.convert("RGB")
            if im.width > 1280 or im.height > 720:
                im.thumbnail((1280, 720), _PILImage.Resampling.LANCZOS)
            max_b = max(35, int(max_kb)) * 1024
            best = raw_img_bytes
            for q in (74, 68, 64, 58):
                buf = io.BytesIO()
                im.save(buf, format="JPEG", quality=q, subsampling="4:2:0", optimize=True, progressive=True)
                best = buf.getvalue()
                if len(best) <= max_b:
                    break
            return best, "jpg"
        except Exception:
            return raw_img_bytes, ext_l or "jpg"

    @staticmethod
    def _build_cloudflare_headers_bytes() -> bytes:
        return (
            "/assets/*\n"
            "  Cache-Control: public, max-age=31536000, immutable\n\n"
            "/logo.png\n"
            "  Cache-Control: public, max-age=2592000\n\n"
            "/favicon.ico\n"
            "  Cache-Control: public, max-age=2592000\n\n"
            "/posts/*.json\n"
            "  Cache-Control: public, max-age=300, stale-while-revalidate=600\n"
            "  X-Robots-Tag: noindex\n\n"
            "/posts.json\n"
            "  Cache-Control: public, max-age=300, stale-while-revalidate=600\n"
            "  X-Robots-Tag: noindex\n\n"
            "/orders/*.json\n"
            "  Cache-Control: public, max-age=300, stale-while-revalidate=600\n"
            "  X-Robots-Tag: noindex\n"
        ).encode("utf-8")

    def _prepare_thumb_asset(
        self,
        now: datetime.datetime,
        slug: str,
        thumb_url: str = "",
        local_thumb_path: str | None = None,
        thumb_bytes: bytes | None = None,
        thumb_ext: str = "jpg",
    ) -> tuple[str, str | None, bytes | None]:
        img_data = thumb_bytes
        ext = thumb_ext
        self._last_thumb_sm = ("", None, None)
        if _PILImage is None and not self._pil_warned:
            self._pil_warned = True
            print("   ⚠️ Pillow (PIL) is not installed — skipping -m.webp thumbnail optimization. Install 'Pillow' in workflow/requirements.txt.")

        if not img_data and local_thumb_path and os.path.exists(local_thumb_path):
            with open(local_thumb_path, "rb") as f:
                img_data = f.read()
            ext = os.path.splitext(local_thumb_path)[1].lstrip(".") or "jpg"

        if img_data:
            img_data, ext = self._optimize_full_thumb_bytes(img_data, ext=ext, max_kb=72)
            rel_path = f"assets/thumbs/{now.year}/{now.month:02d}/{slug}.{ext}"
            sm_bytes = self._encode_responsive_webp(img_data, target_w=640, target_h=360, max_kb=20)
            if sm_bytes:
                sm_rel = f"assets/thumbs/{now.year}/{now.month:02d}/{slug}-m.webp"
                self._last_thumb_sm = (urljoin(self.site_base_url + "/", sm_rel), sm_rel, sm_bytes)
            return urljoin(self.site_base_url + "/", rel_path), rel_path, img_data

        # Handle callers that passed thumb_url (e.g. via upload_thumbnail() or external CDN URL)
        t_clean = str(thumb_url or "").strip()
        if t_clean:
            cached_sm = self._uploaded_thumb_sm_by_url.get(self._normalize_url_key(t_clean))
            if cached_sm:
                self._last_thumb_sm = (cached_sm, None, None)
                return t_clean, None, None
            t_low = t_clean.lower().split("?")[0]
            if (
                _PILImage is not None
                and t_clean.startswith(("http://", "https://"))
                and not t_low.endswith(("-m.webp", ".svg", "/logo.png", "/favicon.ico"))
            ):
                base_prefix = self.site_base_url.rstrip("/") + "/"
                try:
                    resp_img = requests.get(t_clean, timeout=10)
                    ct = str(resp_img.headers.get("Content-Type") or "").lower()
                    if resp_img.status_code == 200 and resp_img.content and ("image" in ct or t_low.endswith((".jpg", ".jpeg", ".png", ".webp"))):
                        if t_clean.startswith(base_prefix):
                            rel_src = t_clean[len(base_prefix):].split("?")[0].lstrip("/")
                            if rel_src.startswith("assets/"):
                                sm_bytes = self._encode_responsive_webp(resp_img.content, target_w=640, target_h=360, max_kb=20)
                                if sm_bytes:
                                    stem = os.path.splitext(rel_src)[0]
                                    sm_rel = f"{stem}-m.webp"
                                    sm_url = urljoin(base_prefix, sm_rel)
                                    self._last_thumb_sm = (sm_url, sm_rel, sm_bytes)
                                return t_clean, None, None
                        else:
                            dl_ext = os.path.splitext(t_low)[1].lstrip(".") or "jpg"
                            if dl_ext not in ("jpg", "jpeg", "png", "webp"):
                                dl_ext = "jpg"
                            opt_dl, opt_ext = self._optimize_full_thumb_bytes(resp_img.content, ext=dl_ext, max_kb=72)
                            rel_path = f"assets/thumbs/{now.year}/{now.month:02d}/{slug}.{opt_ext}"
                            sm_bytes = self._encode_responsive_webp(opt_dl, target_w=640, target_h=360, max_kb=20)
                            if sm_bytes:
                                sm_rel = f"assets/thumbs/{now.year}/{now.month:02d}/{slug}-m.webp"
                                self._last_thumb_sm = (urljoin(base_prefix, sm_rel), sm_rel, sm_bytes)
                            return urljoin(base_prefix, rel_path), rel_path, opt_dl
                except Exception:
                    pass
            return t_clean, None, None

        return f"{self.site_base_url}/logo.png", None, None

    def publish_post(
        self,
        title: str,
        body_html: str,
        labels: list[str] | None = None,
        description: str = "",
        thumb_url: str = "",
        local_thumb_path: str | None = None,
        thumb_bytes: bytes | None = None,
        thumb_ext: str = "jpg",
        custom_slug: str | None = None,
    ) -> dict:
        now = datetime.datetime.now(IST_TZ)
        iso_str = now.isoformat(timespec="seconds")
        slug = custom_slug or f"{self.slugify(title)}-{now.strftime('%H%M%S')}"
        post_path = f"posts/{now.year}/{now.month:02d}/{slug}.html"
        public_rel_path = f"posts/{now.year}/{now.month:02d}/{slug}" if self.use_clean_urls else post_path
        post_url = urljoin(self.site_base_url + "/", public_rel_path)

        final_thumb_url, thumb_rel_path, thumb_raw_bytes = self._prepare_thumb_asset(
            now=now,
            slug=slug,
            thumb_url=thumb_url,
            local_thumb_path=local_thumb_path,
            thumb_bytes=thumb_bytes,
            thumb_ext=thumb_ext,
        )
        if thumb_url and thumb_url in body_html and final_thumb_url != thumb_url:
            body_html = body_html.replace(thumb_url, final_thumb_url)
        body_html = body_html.replace("__MM_THUMB_URL__", final_thumb_url)
        body_html = body_html.replace("__MM_POST_URL__", post_url)
        body_html = body_html.replace("__MM_URL_EN__", post_url)
        body_html = self._clean_internal_static_links(body_html)
        body_html = self._inject_schema_url(
            body_html,
            post_url,
            in_language="en-IN",
            lang_code="en",
            thumb_url=final_thumb_url,
            published_iso=iso_str,
            labels=labels,
        )

        clean_desc = self.truncate_text(
            description or self._plain_text_from_html(body_html),
            max_len=155,
            lang_code="en",
        )
        writing_style = self._extract_writing_style(body_html)

        page_html = self.build_post_html(
            title=title,
            body_html=body_html,
            labels=labels,
            description=clean_desc,
            thumb_url=final_thumb_url,
            canonical_url=post_url,
            published_iso=iso_str,
            lang_code="en",
        )
        self._validate_final_page_html(page_html, post_url, require_hreflang=False)

        post_index_entry = {
            "title": title,
            "slug": slug,
            "url": post_url,
            "labels": labels or ["MARKET NEWS"],
            "category": (labels[0] if labels else "MARKET NEWS"),
            "excerpt": clean_desc,
            "description": clean_desc,
            "thumb": final_thumb_url,
            "thumbnail": final_thumb_url,
            "date": now.strftime("%d %b %Y"),
            "iso_date": iso_str,
        }
        sm_url_1, sm_rel_1, sm_bytes_1 = getattr(self, "_last_thumb_sm", ("", None, None))
        if sm_url_1:
            post_index_entry["thumb_sm"] = sm_url_1
        if writing_style:
            post_index_entry["writing_style"] = writing_style

        def _do_atomic_publish():
            files_map = {post_path: page_html.encode("utf-8")}
            if thumb_rel_path and thumb_raw_bytes:
                files_map[thumb_rel_path] = thumb_raw_bytes
            if sm_rel_1 and sm_bytes_1:
                files_map[sm_rel_1] = sm_bytes_1
            files_map.update(self._build_paginated_index_files(post_index_entry))
            files_map["sitemap.xml"] = self._build_updated_sitemap_bytes([post_url], lastmod=now.strftime("%Y-%m-%d"))
            files_map["news-sitemap.xml"] = self._build_updated_news_sitemap_bytes(
                [{"url": post_url, "title": title, "language": "en"}],
                pub_dt=now,
            )
            self._commit_files_atomic(files_map, f"Publish post: {title[:60]}")

        self._run_with_conflict_retry(_do_atomic_publish)
        self._ping_websub_hub()
        self._ping_indexnow([post_url])
        return {
            "ok": True,
            "url": post_url,
            "path": post_path,
            "thumbnail": final_thumb_url,
        }

    def publish_multilingual_post(
        self,
        lang_payloads: dict[str, dict],
        labels: list[str] | None = None,
        thumb_url: str = "",
        local_thumb_path: str | None = None,
        thumb_bytes: bytes | None = None,
        thumb_ext: str = "jpg",
        custom_slug: str | None = None,
        replace_slugs: list[str] | None = None,
        auto_redirect: bool = True,
    ) -> dict:
        if "en" not in lang_payloads or not lang_payloads["en"].get("title"):
            raise ValueError("publish_multilingual_post requires at least an 'en' payload with 'title'.")

        now = datetime.datetime.now(IST_TZ)
        iso_str = now.isoformat(timespec="seconds")
        en_title = str(lang_payloads["en"]["title"]).strip()
        en_custom_slug = str(lang_payloads["en"].get("slug") or "").strip()
        slug = (
            self.slugify(en_custom_slug, max_len=68)
            if en_custom_slug
            else (custom_slug or f"{self.slugify(en_title)}-{now.strftime('%H%M%S')}")
        )
        active_langs = [lc for lc in LANG_ORDER if lc in lang_payloads and lang_payloads[lc].get("body_html")]

        lang_slugs = {}
        file_paths = {}
        public_urls = {}
        for lc in active_langs:
            item_slug_raw = str(lang_payloads[lc].get("slug") or "").strip()
            lc_slug = self.slugify(item_slug_raw, max_len=68) if item_slug_raw else slug
            lang_slugs[lc] = lc_slug
            prefix = "" if lc == "en" else f"{lc}/"
            fpath = f"{prefix}posts/{now.year}/{now.month:02d}/{lc_slug}.html"
            pub_rel = f"{prefix}posts/{now.year}/{now.month:02d}/{lc_slug}" if self.use_clean_urls else fpath
            file_paths[lc] = fpath
            public_urls[lc] = urljoin(self.site_base_url + "/", pub_rel)

        final_thumb_url, thumb_rel_path, thumb_raw_bytes = self._prepare_thumb_asset(
            now=now,
            slug=slug,
            thumb_url=thumb_url,
            local_thumb_path=local_thumb_path,
            thumb_bytes=thumb_bytes,
            thumb_ext=thumb_ext,
        )

        ready_langs = [
            lc for lc in active_langs
            if not self._is_pending_placeholder_html(str(lang_payloads[lc].get("body_html") or ""))
        ] or ["en"]
        ready_hreflang_urls = {lc: public_urls[lc] for lc in ready_langs}

        built_pages = {}
        clean_descs = {}
        detected_style = ""
        for lc in active_langs:
            item = lang_payloads[lc]
            l_title = str(item.get("title") or en_title).strip()
            l_body = str(item.get("body_html") or "")
            l_url = public_urls[lc]
            is_pending_lang = lc not in ready_langs
            if not detected_style:
                detected_style = self._extract_writing_style(l_body)

            if thumb_url and thumb_url in l_body and final_thumb_url != thumb_url:
                l_body = l_body.replace(thumb_url, final_thumb_url)
            l_body = l_body.replace("__MM_THUMB_URL__", final_thumb_url)
            l_body = l_body.replace("__MM_POST_URL__", l_url)
            for code in LANG_ORDER:
                ph = f"__MM_URL_{code.upper()}__"
                l_body = l_body.replace(ph, public_urls.get(code, public_urls["en"]))

            l_body = self._clean_internal_static_links(l_body)
            l_body = self._inject_schema_url(
                l_body,
                l_url,
                in_language=LANG_META[lc]["html_lang"],
                lang_code=lc,
                thumb_url=final_thumb_url,
                published_iso=iso_str,
                labels=labels,
            )
            l_desc = self.truncate_text(
                item.get("description") or self._plain_text_from_html(l_body),
                max_len=155,
                lang_code=lc,
            )
            clean_descs[lc] = l_desc

            page_html = self.build_post_html(
                title=l_title,
                body_html=l_body,
                labels=labels,
                description=l_desc,
                thumb_url=final_thumb_url,
                canonical_url=l_url,
                published_iso=iso_str,
                lang_code=lc,
                hreflang_urls=ready_hreflang_urls if (not is_pending_lang and len(ready_langs) > 1) else None,
                noindex=is_pending_lang,
            )
            self._validate_final_page_html(
                page_html,
                l_url,
                require_hreflang=(not is_pending_lang and len(ready_langs) > 1),
            )
            built_pages[lc] = (l_title, page_html)

        langs_index_meta = {}
        for lc in active_langs:
            l_title, _ = built_pages[lc]
            langs_index_meta[lc] = {
                "title": l_title,
                "slug": lang_slugs[lc],
                "url": public_urls[lc],
                "excerpt": clean_descs[lc],
            }

        post_index_entry = {
            "title": en_title,
            "slug": slug,
            "url": public_urls["en"],
            "labels": labels or ["MARKET NEWS"],
            "category": (labels[0] if labels else "MARKET NEWS"),
            "excerpt": clean_descs["en"],
            "description": clean_descs["en"],
            "thumb": final_thumb_url,
            "thumbnail": final_thumb_url,
            "date": now.strftime("%d %b %Y"),
            "iso_date": iso_str,
            "langs": langs_index_meta,
        }
        sm_url_m, sm_rel_m, sm_bytes_m = getattr(self, "_last_thumb_sm", ("", None, None))
        if sm_url_m:
            post_index_entry["thumb_sm"] = sm_url_m
        if detected_style:
            post_index_entry["writing_style"] = detected_style

        redirected_slugs_used: list[str] = []

        def _do_atomic_multilingual_publish():
            primary_existing = self._read_json_list(PRIMARY_INDEX_PATH)
            auto_old = self._find_superseded_daily_slugs(primary_existing, slug, labels, now) if auto_redirect else []
            explicit_old = [
                re.sub(r"\.html$", "", str(s or "").strip().strip("/").rsplit("/", 1)[-1], flags=re.I).lower()
                for s in (replace_slugs or [])
                if str(s or "").strip()
            ]
            old_slugs_clean = [
                s for s in dict.fromkeys(explicit_old + auto_old)
                if s and s != str(slug).strip().lower()
            ]
            redirected_slugs_used[:] = old_slugs_clean

            files_map = {}
            if thumb_rel_path and thumb_raw_bytes:
                files_map[thumb_rel_path] = thumb_raw_bytes
            if sm_rel_m and sm_bytes_m:
                files_map[sm_rel_m] = sm_bytes_m
            for lc in active_langs:
                _, page_html = built_pages[lc]
                files_map[file_paths[lc]] = page_html.encode("utf-8")

            remove_urls: list[str] = []
            for old_sl in old_slugs_clean:
                for lc in active_langs:
                    prefix = "" if lc == "en" else f"{lc}/"
                    old_fpath = f"{prefix}posts/{now.year}/{now.month:02d}/{old_sl}.html"
                    old_pub_rel = f"{prefix}posts/{now.year}/{now.month:02d}/{old_sl}" if self.use_clean_urls else old_fpath
                    old_pub_url = urljoin(self.site_base_url + "/", old_pub_rel)
                    remove_urls.append(old_pub_url)
                    l_title_for_rd = built_pages[lc][0]
                    files_map[old_fpath] = self._build_redirect_html(
                        target_url=public_urls[lc],
                        title=l_title_for_rd,
                        lang_code=lc,
                    ).encode("utf-8")

            files_map.update(
                self._build_paginated_index_files(
                    post_index_entry,
                    remove_urls=remove_urls,
                    preloaded_primary=primary_existing,
                )
            )
            files_map["sitemap.xml"] = self._build_updated_sitemap_bytes(
                [public_urls[lc] for lc in ready_langs],
                lastmod=now.strftime("%Y-%m-%d"),
                remove_urls=remove_urls,
            )
            files_map["news-sitemap.xml"] = self._build_updated_news_sitemap_bytes(
                [
                    {
                        "url": public_urls[lc],
                        "title": built_pages[lc][0],
                        "language": LANG_META[lc]["news_lang"],
                    }
                    for lc in ready_langs
                ],
                pub_dt=now,
                remove_urls=remove_urls,
            )
            langs_tag = "/".join(lc.upper() for lc in active_langs)
            self._commit_files_atomic(
                files_map,
                f"Publish [{langs_tag}] post: {en_title[:50]}",
            )
            if old_slugs_clean:
                print(f"   🔄 Auto-redirected {len(old_slugs_clean)} superseded slug(s) -> /{slug}: {', '.join(old_slugs_clean)}")

        self._run_with_conflict_retry(_do_atomic_multilingual_publish)
        self._ping_websub_hub()
        self._ping_indexnow([public_urls[lc] for lc in ready_langs])
        return {
            "ok": True,
            "url": public_urls["en"],
            "urls": public_urls,
            "slugs": lang_slugs,
            "paths": file_paths,
            "thumbnail": final_thumb_url,
            "redirected_slugs": redirected_slugs_used,
        }


_DEFAULT_PUBLISHER = None


def _get_publisher() -> WebPublisher:
    global _DEFAULT_PUBLISHER
    if _DEFAULT_PUBLISHER is None:
        _DEFAULT_PUBLISHER = WebPublisher()
    return _DEFAULT_PUBLISHER


def fetch_existing_posts(limit: int = 50) -> list[dict]:
    return _get_publisher().fetch_existing_posts(limit=limit)


def publish_to_website(
    title: str,
    article_html: str,
    labels: list[str] | None = None,
    meta_desc: str = "",
    thumb_url: str = "",
    local_thumb_path: str | None = None,
) -> str:
    res = _get_publisher().publish_post(
        title=title,
        body_html=article_html,
        labels=labels,
        description=meta_desc,
        thumb_url=thumb_url,
        local_thumb_path=local_thumb_path,
    )
    return res["url"]


def publish_multilingual_to_website(
    lang_payloads: dict[str, dict],
    labels: list[str] | None = None,
    thumb_url: str = "",
    local_thumb_path: str | None = None,
    custom_slug: str | None = None,
    replace_slugs: list[str] | None = None,
    auto_redirect: bool = True,
) -> dict:
    return _get_publisher().publish_multilingual_post(
        lang_payloads=lang_payloads,
        labels=labels,
        thumb_url=thumb_url,
        local_thumb_path=local_thumb_path,
        custom_slug=custom_slug,
        replace_slugs=replace_slugs,
        auto_redirect=auto_redirect,
    )


def update_order_tracker(order_entry: dict) -> None:
    _get_publisher().upsert_order_tracker_entry(order_entry)


def cleanup_existing_sitemaps() -> dict:
    """One-shot cleanup of sitemap.xml & news-sitemap.xml (strips .html, www, junk & expired intraday pivots)."""
    pub = _get_publisher()
    now = datetime.datetime.now(IST_TZ)

    def _do_clean():
        files_map = {
            "sitemap.xml": pub._build_updated_sitemap_bytes([], lastmod=now.strftime("%Y-%m-%d")),
            "news-sitemap.xml": pub._build_updated_news_sitemap_bytes([], pub_dt=now),
        }
        pub._commit_files_atomic(files_map, "chore(seo): clean canonical sitemap.xml & news-sitemap.xml")

    pub._run_with_conflict_retry(_do_clean)
    return {"ok": True, "cleaned_at": now.isoformat(timespec="seconds")}


def sync_homepage_ssr() -> dict:
    """
    One-shot PageSpeed 95+ booster:
      1) Generates tiny 640x360 WebP (`-m.webp`, ~15 KB each) for the top 35 homepage posts missing `thumb_sm`.
      2) Generates crisp 64x64 WebP (`assets/logo-64.webp`, ~2 KB) from `logo.png`.
      3) Writes Cloudflare Pages `_headers` (1-year immutable cache for `/assets/*` & `/logo.png`).
      4) Syncs `index.html` Hero LCP responsive WebP preload + SSR Hero + Breaking News in 1 atomic commit.
    """
    pub = _get_publisher()
    now = datetime.datetime.now(IST_TZ)
    opt_count = 0

    def _do_sync():
        nonlocal opt_count
        posts = pub._read_json_list(PRIMARY_INDEX_PATH) or pub._read_json_list(BACKUP_INDEX_PATH)
        if not posts:
            raise RuntimeError("posts/index.json is empty; cannot sync homepage SSR.")

        files_map: dict[str, bytes] = {}
        index_changed = False
        base_prefix = pub.site_base_url.rstrip("/") + "/"

        if _PILImage is not None:
            for p_item in posts[:35]:
                if not isinstance(p_item, dict) or p_item.get("thumb_sm"):
                    continue
                t_url = str(p_item.get("thumb") or p_item.get("thumbnail") or "").strip()
                if not t_url:
                    continue
                if t_url.startswith("/"):
                    t_url = urljoin(base_prefix, t_url.lstrip("/"))
                if not t_url.startswith(base_prefix) or t_url.lower().endswith("-m.webp"):
                    continue
                rel_src = t_url[len(base_prefix):].split("?")[0].lstrip("/")
                if not rel_src.startswith("assets/"):
                    continue
                try:
                    resp_img = requests.get(t_url, timeout=12)
                    if resp_img.status_code != 200 or not resp_img.content:
                        continue
                    sm_b = pub._encode_responsive_webp(resp_img.content, target_w=640, target_h=360, max_kb=20)
                    if sm_b:
                        stem = os.path.splitext(rel_src)[0]
                        sm_rel = f"{stem}-m.webp"
                        files_map[sm_rel] = sm_b
                        p_item["thumb_sm"] = urljoin(base_prefix, sm_rel)
                        index_changed = True
                        opt_count += 1
                except Exception:
                    continue

            try:
                r_lg = requests.get(f"{pub.site_base_url}/logo.png", timeout=10)
                if r_lg.status_code == 200 and r_lg.content:
                    lg_b = pub._encode_responsive_webp(r_lg.content, target_w=64, target_h=64, max_kb=6)
                    if lg_b:
                        files_map["assets/logo-64.webp"] = lg_b
            except Exception:
                pass

        files_map["_headers"] = pub._build_cloudflare_headers_bytes()

        if index_changed:
            p_bytes = json.dumps(posts, ensure_ascii=False, indent=2).encode("utf-8")
            files_map[PRIMARY_INDEX_PATH] = p_bytes
            files_map[BACKUP_INDEX_PATH] = p_bytes

        home_bytes = pub._build_updated_home_index_bytes(posts)
        if home_bytes:
            files_map["index.html"] = home_bytes

        if not files_map:
            return False
        pub._commit_files_atomic(files_map, f"perf(home): sync SSR hero WebP + optimize {opt_count} thumbs + cache headers")
        return True

    updated = pub._run_with_conflict_retry(_do_sync)
    return {"ok": True, "updated": bool(updated), "thumbs_optimized_webp": opt_count, "synced_at": now.isoformat(timespec="seconds")}


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description="Market Munafa WebPublisher SEO & Speed Utility")
    parser.add_argument("--clean-sitemap", action="store_true", help="Clean & canonicalize sitemap.xml and news-sitemap.xml immediately")
    parser.add_argument("--sync-home", action="store_true", help="Sync index.html SSR Hero LCP image & Breaking News from latest posts/index.json")
    args = parser.parse_args()
    if args.clean_sitemap:
        res = cleanup_existing_sitemaps()
        print("✅ Sitemap cleanup complete:", res)
    if args.sync_home:
        res2 = sync_homepage_ssr()
        print("✅ Homepage SSR sync complete:", res2)
