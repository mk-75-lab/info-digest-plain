#!/usr/bin/env python3
"""
Quiet Info Digest - 公開RSSフィードから個人用の静的まとめHTMLを生成するスクリプト
Python 3 標準ライブラリのみで動作します（追加インストール不要）。
RSS 2.0 / Atom / RSS 1.0 (RDF) に対応しています。
"""

from __future__ import annotations

import argparse
import dataclasses
import datetime
import email.utils
import gzip
import html
import json
import re
import sys
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Any

JST = datetime.timezone(datetime.timedelta(hours=9), name="JST")

# XML 1.0 で不正な制御文字を除去するための正規表現
INVALID_XML_CHARS_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]")
SCRIPT_STYLE_RE = re.compile(r"<(script|style)\b[^>]*>.*?</\1>", re.IGNORECASE | re.DOTALL)
HTML_TAG_RE = re.compile(r"<[^>]+>")
WHITESPACE_RE = re.compile(r"\s+")
TRAILING_SOURCE_RE = re.compile(r"\s+[-－—|｜]\s+[^-－—|｜]{1,40}$")
TRAILING_PAREN_SOURCE_RE = re.compile(r"\s*[(\（][^)）]{1,30}[)）]\s*$")
LEADING_BRACKET_TAG_RE = re.compile(r"^(?:\[[^\]]{1,30}\]\s*)+")
TRACKING_QUERY_PREFIXES = ("utm_", "fbclid", "gclid", "mc_cid", "mc_eid")


@dataclasses.dataclass
class Article:
    title: str
    url: str
    summary: str
    published: datetime.datetime | None
    published_raw: str


@dataclasses.dataclass
class SkippedFeed:
    genre_name: str
    feed_name: str
    url: str
    reason: str


def local_name(tag: str) -> str:
    """XMLタグ名から名前空間プレフィックスを除去したローカル名を返す。"""
    if "}" in tag:
        return tag.rsplit("}", 1)[1].lower()
    if ":" in tag:
        return tag.rsplit(":", 1)[1].lower()
    return tag.lower()


def normalize_for_match(text: str) -> str:
    """検索・重複判定用にUnicode正規化(NFKC)し、小文字化・空白正規化する。"""
    normalized = unicodedata.normalize("NFKC", text)
    normalized = WHITESPACE_RE.sub(" ", normalized).strip().lower()
    return normalized


def normalize_title_for_dedup(title: str) -> str:
    """重複排除用に末尾の配信元表記（例: ' - メディア名', '(GAME Watch)'）を除いて正規化する。"""
    cleaned = unicodedata.normalize("NFKC", title).strip()
    cleaned = TRAILING_SOURCE_RE.sub("", cleaned).strip()
    cleaned = TRAILING_PAREN_SOURCE_RE.sub("", cleaned).strip()
    cleaned = WHITESPACE_RE.sub(" ", cleaned).lower()
    return cleaned


def is_redundant_summary(title: str, summary: str) -> bool:
    """要約がタイトルの単純な繰り返しに過ぎないか判定する。"""
    if not summary:
        return True
    norm_title = normalize_for_match(title)
    norm_summary = normalize_for_match(summary)
    if norm_summary == norm_title:
        return True
    # Googleニュース等の「タイトル - 媒体名」と「タイトル 媒体名」の重複を検出
    if norm_summary == normalize_for_match(title.replace(" - ", " ")):
        return True
    # タイトル先頭の [カテゴリ] 等のタグを除いた文字列と一致する場合
    stripped_title = normalize_for_match(LEADING_BRACKET_TAG_RE.sub("", title))
    if stripped_title and norm_summary == stripped_title:
        return True
    return False


def normalize_url(url: str) -> str:
    """重複排除用にURLを正規化する（トラッキングパラメータや末尾スラッシュを吸収）。"""
    url = url.strip()
    if not url:
        return ""
    try:
        parsed = urllib.parse.urlsplit(url)
    except ValueError:
        return url

    scheme = parsed.scheme.lower()
    netloc = parsed.netloc.lower()
    path = parsed.path.rstrip("/") or "/"

    query_pairs = urllib.parse.parse_qsl(parsed.query, keep_blank_values=True)
    filtered_pairs = [
        (k, v)
        for k, v in query_pairs
        if not any(k.lower().startswith(prefix) for prefix in TRACKING_QUERY_PREFIXES)
    ]
    query = urllib.parse.urlencode(filtered_pairs, doseq=True)
    return urllib.parse.urlunsplit((scheme, netloc, path, query, ""))


def is_safe_http_url(url: str) -> bool:
    """HTMLリンクとして安全な http/https URL か判定する。"""
    try:
        parsed = urllib.parse.urlsplit(url.strip())
    except ValueError:
        return False
    return parsed.scheme.lower() in ("http", "https") and bool(parsed.netloc)


def clean_text(raw: str, max_length: int | None = None) -> str:
    """HTMLタグと余分な空白を除去し、必要に応じて文字数を丸める。"""
    if not raw:
        return ""
    # 二重エスケープされたHTMLも含めて展開してからタグ除去
    text = html.unescape(raw)
    text = SCRIPT_STYLE_RE.sub(" ", text)
    text = HTML_TAG_RE.sub(" ", text)
    text = html.unescape(text)
    text = WHITESPACE_RE.sub(" ", text).strip()

    if max_length is not None and len(text) > max_length:
        text = text[: max_length - 1].rstrip() + "…"
    return text


def parse_datetime(raw: str) -> datetime.datetime | None:
    """RSS (RFC 2822) や Atom / DC (ISO 8601) の日時文字列を JST の datetime に変換する。"""
    if not raw:
        return None
    value = raw.strip()
    if not value:
        return None

    # 1. RFC 2822 形式 (例: Mon, 29 Dec 2026 12:00:00 +0900)
    try:
        dt = email.utils.parsedate_to_datetime(value)
        if dt is not None:
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=JST)
            return dt.astimezone(JST)
    except (TypeError, ValueError, IndexError):
        pass

    # 2. ISO 8601 形式 (例: 2026-12-29T12:00:00Z, 2026-12-29T12:00:00+09:00)
    iso_candidate = value
    if iso_candidate.endswith("Z"):
        iso_candidate = iso_candidate[:-1] + "+00:00"
    try:
        dt = datetime.datetime.fromisoformat(iso_candidate)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=JST)
        return dt.astimezone(JST)
    except ValueError:
        pass

    # 3. よくある簡易日付形式のフォールバック
    for fmt in ("%Y/%m/%d %H:%M:%S", "%Y/%m/%d %H:%M", "%Y/%m/%d", "%Y-%m-%d"):
        try:
            dt = datetime.datetime.strptime(value, fmt)
            return dt.replace(tzinfo=JST)
        except ValueError:
            continue

    return None


def format_datetime(dt: datetime.datetime | None, raw: str = "") -> str:
    """画面表示用の日付文字列を生成する。"""
    if dt is not None:
        return dt.strftime("%Y-%m-%d %H:%M")
    cleaned = clean_text(raw, max_length=32)
    return cleaned if cleaned else "日付不明"


def decode_xml_bytes(data: bytes, content_type: str | None) -> str:
    """HTTPレスポンスのバイト列を適切にデコードする。"""
    # XML宣言の encoding="..." を確認
    head = data[:256].decode("ascii", errors="ignore")
    xml_enc_match = re.search(r'encoding=["\']([A-Za-z0-9._-]+)["\']', head)

    candidates: list[str] = []
    if xml_enc_match:
        candidates.append(xml_enc_match.group(1))
    if content_type:
        ct_match = re.search(r"charset=([A-Za-z0-9._-]+)", content_type, re.IGNORECASE)
        if ct_match:
            candidates.append(ct_match.group(1))
    candidates.extend(["utf-8-sig", "utf-8", "cp932", "euc_jp"])

    for enc in candidates:
        try:
            return data.decode(enc)
        except (LookupError, UnicodeDecodeError):
            continue
    return data.decode("utf-8", errors="replace")


def fetch_feed_xml(url: str, user_agent: str, timeout: float) -> str:
    """公開RSS/AtomフィードをHTTP GETで取得し、XML文字列を返す。"""
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": user_agent,
            "Accept": "application/rss+xml, application/atom+xml, application/xml, text/xml;q=0.9, */*;q=0.1",
            "Accept-Encoding": "gzip",
        },
        method="GET",
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw_bytes = resp.read()
        content_encoding = resp.headers.get("Content-Encoding", "")
        if "gzip" in content_encoding.lower():
            raw_bytes = gzip.decompress(raw_bytes)
        content_type = resp.headers.get("Content-Type")
        return decode_xml_bytes(raw_bytes, content_type)


def get_child_texts(elem: ET.Element) -> dict[str, list[ET.Element]]:
    """子要素をローカル名でグルーピングする。"""
    children: dict[str, list[ET.Element]] = {}
    for child in elem:
        name = local_name(child.tag)
        children.setdefault(name, []).append(child)
    return children


def first_text(children: dict[str, list[ET.Element]], *names: str) -> str:
    """指定した候補ローカル名のうち最初に見つかった非空テキストを返す。"""
    for name in names:
        for elem in children.get(name, []):
            text = "".join(elem.itertext()).strip()
            if text:
                return text
    return ""


def extract_atom_link(children: dict[str, list[ET.Element]]) -> str:
    """Atomの<link>要素から記事URLを抽出する。"""
    links = children.get("link", [])
    fallback = ""
    for link_el in links:
        href = (link_el.attrib.get("href") or "".join(link_el.itertext())).strip()
        if not href:
            continue
        rel = (link_el.attrib.get("rel") or "alternate").strip().lower()
        if rel == "alternate":
            return href
        if not fallback:
            fallback = href
    return fallback


def parse_feed(xml_text: str, max_summary_length: int) -> list[Article]:
    """RSS 2.0 / Atom / RSS 1.0 (RDF) のXMLをパースしてArticleリストを返す。"""
    sanitized = INVALID_XML_CHARS_RE.sub("", xml_text).lstrip("\ufeff \t\r\n")
    root = ET.fromstring(sanitized)
    root_tag = local_name(root.tag)

    articles: list[Article] = []

    if root_tag == "feed":
        # Atom 1.0
        for child in root:
            if local_name(child.tag) != "entry":
                continue
            children = get_child_texts(child)
            title = clean_text(first_text(children, "title"))
            url = extract_atom_link(children)
            if not title or not is_safe_http_url(url):
                continue
            raw_summary = first_text(children, "summary", "content", "subtitle")
            summary = clean_text(raw_summary, max_length=max_summary_length)
            if is_redundant_summary(title, summary):
                summary = ""
            raw_date = first_text(children, "published", "updated", "date")
            published = parse_datetime(raw_date)
            articles.append(
                Article(
                    title=title,
                    url=url,
                    summary=summary,
                    published=published,
                    published_raw=raw_date,
                )
            )
    else:
        # RSS 2.0 (<rss><channel><item>) または RSS 1.0 (<rdf:RDF><item>)
        items: list[ET.Element] = []
        if root_tag == "rss":
            for child in root:
                if local_name(child.tag) == "channel":
                    for sub in child:
                        if local_name(sub.tag) == "item":
                            items.append(sub)
        elif root_tag == "rdf":
            for child in root:
                if local_name(child.tag) == "item":
                    items.append(child)
        else:
            # 想定外のルートでも <item> / <entry> を探索してフォールバック
            for elem in root.iter():
                if local_name(elem.tag) in ("item", "entry"):
                    items.append(elem)

        for item in items:
            children = get_child_texts(item)
            title = clean_text(first_text(children, "title"))
            url = first_text(children, "link") or extract_atom_link(children)
            if not title or not is_safe_http_url(url):
                continue
            raw_summary = first_text(children, "description", "encoded", "summary", "content")
            summary = clean_text(raw_summary, max_length=max_summary_length)
            if is_redundant_summary(title, summary):
                summary = ""
            raw_date = first_text(children, "pubdate", "date", "published", "updated")
            published = parse_datetime(raw_date)
            articles.append(
                Article(
                    title=title,
                    url=url,
                    summary=summary,
                    published=published,
                    published_raw=raw_date,
                )
            )

    return articles


def matches_keywords(
    article: Article,
    keywords: list[str],
    required_keywords: list[str] | None = None,
) -> bool:
    """タイトルまたは要約にキーワードが含まれるか判定する。"""
    haystack = normalize_for_match(f"{article.title} {article.summary}")

    if required_keywords:
        norm_required = [normalize_for_match(kw) for kw in required_keywords if kw.strip()]
        if norm_required and not any(kw in haystack for kw in norm_required):
            return False

    norm_keywords = [normalize_for_match(kw) for kw in keywords if kw.strip()]
    if not norm_keywords:
        return True
    return any(kw in haystack for kw in norm_keywords)


def deduplicate_articles(articles: list[Article]) -> list[Article]:
    """URLまたはタイトルで重複排除し、日付の新しい順に並べる。"""
    # 重複時は「要約がある記事・直接リンクの記事」を優先して残すため、マップで統合してからソートする
    min_dt = datetime.datetime(1970, 1, 1, tzinfo=JST)

    def quality_score(art: Article) -> tuple[int, int, int, datetime.datetime]:
        is_direct = 0 if "news.google.com" in art.url else 1
        has_summary = 1 if art.summary else 0
        has_date = 1 if art.published is not None else 0
        return (has_summary, is_direct, has_date, art.published or min_dt)

    by_key: dict[str, Article] = {}
    url_to_key: dict[str, str] = {}

    for article in articles:
        norm_url = normalize_url(article.url)
        title_key = normalize_title_for_dedup(article.title) or norm_url

        existing_key = url_to_key.get(norm_url)
        if existing_key is None and title_key in by_key:
            existing_key = title_key

        if existing_key is not None:
            existing = by_key[existing_key]
            if quality_score(article) > quality_score(existing):
                by_key[existing_key] = article
            url_to_key[norm_url] = existing_key
        else:
            by_key[title_key] = article
            url_to_key[norm_url] = title_key

    return sorted(
        by_key.values(),
        key=lambda a: (a.published is not None, a.published or min_dt),
        reverse=True,
    )


def render_html(
    site_title: str,
    site_subtitle: str,
    sections: list[dict[str, Any]],
    generated_at: datetime.datetime,
) -> str:
    """落ち着いたダークモードの単一HTMLページを生成する。"""
    nav_links: list[str] = []
    section_blocks: list[str] = []

    for sec in sections:
        sec_id = html.escape(sec["id"], quote=True)
        sec_name = html.escape(sec["name"])
        items: list[Article] = sec["articles"]
        count = len(items)
        visible = max(1, int(sec.get("visible_items", 20)))
        visible = min(visible, count) if count else visible

        nav_links.append(
            f'<a class="nav-chip" href="#{sec_id}">{sec_name} <span class="count">{count}</span></a>'
        )

        if items:
            item_html_list: list[str] = []
            for index, art in enumerate(items):
                safe_url = html.escape(art.url, quote=True)
                safe_title = html.escape(art.title)
                date_str = html.escape(format_datetime(art.published, art.published_raw))
                summary_html = ""
                if art.summary:
                    safe_summary = html.escape(art.summary)
                    summary_html = f'<p class="item-summary">{safe_summary}</p>'

                hidden_class = " is-hidden" if index >= visible else ""
                item_html_list.append(
                    f"""        <article class="item{hidden_class}">
          <h3 class="item-title"><a href="{safe_url}" target="_blank" rel="noopener noreferrer">{safe_title}</a></h3>
          <time class="item-date">{date_str}</time>
          {summary_html}
        </article>"""
                )
            items_body = "\n".join(item_html_list)
        else:
            items_body = '        <p class="empty">現在、該当する記事はありません。</p>'

        remaining = max(0, count - visible)
        more_html = ""
        if remaining:
            more_html = f"""
        <div class="genre-actions">
          <button type="button" class="more-button" data-action="more">もっと見る（残り{remaining}件）</button>
          <button type="button" class="more-button is-hidden" data-action="less">表示を減らす</button>
        </div>"""
        count_label = f"{visible} / {count}件" if remaining else f"{count}件"
        section_blocks.append(
            f"""      <section class="genre" id="{sec_id}" data-visible="{visible}" data-step="{visible}">
        <div class="genre-header">
          <h2>{sec_name}</h2>
          <span class="genre-count">{count_label}</span>
        </div>
        <div class="item-list">
{items_body}
        </div>{more_html}
      </section>"""
        )

    safe_site_title = html.escape(site_title)
    safe_site_subtitle = html.escape(site_subtitle)
    updated_str = html.escape(generated_at.strftime("%Y-%m-%d %H:%M JST"))
    nav_html = "\n        ".join(nav_links)
    sections_html = "\n\n".join(section_blocks)

    return f"""<!DOCTYPE html>
<html lang="ja">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>{safe_site_title}</title>
  <style>
    :root {{
      --bg: #111317;
      --surface: #181b21;
      --surface-hover: #1e222a;
      --border: #262b35;
      --text: #dce1e8;
      --text-muted: #8f99a8;
      --accent: #8ab4f8;
      --accent-visited: #b39ddb;
    }}

    * {{
      box-sizing: border-box;
    }}

    html {{
      scroll-behavior: smooth;
    }}

    body {{
      margin: 0;
      padding: 0;
      background-color: var(--bg);
      color: var(--text);
      font-family: -apple-system, BlinkMacSystemFont, "Hiragino Kaku Gothic ProN",
        "Hiragino Sans", "Noto Sans JP", "Yu Gothic", Meiryo, sans-serif;
      font-size: 15px;
      line-height: 1.65;
      -webkit-font-smoothing: antialiased;
    }}

    .container {{
      max-width: 780px;
      margin: 0 auto;
      padding: 28px 18px 56px;
    }}

    header {{
      margin-bottom: 28px;
      padding-bottom: 18px;
      border-bottom: 1px solid var(--border);
    }}

    h1 {{
      margin: 0 0 6px;
      font-size: 1.35rem;
      font-weight: 600;
      letter-spacing: 0.02em;
      color: #eef2f7;
    }}

    .subtitle {{
      margin: 0 0 12px;
      font-size: 0.88rem;
      color: var(--text-muted);
    }}

    .updated {{
      margin: 0 0 14px;
      font-size: 0.8rem;
      color: var(--text-muted);
    }}

    nav {{
      display: flex;
      flex-wrap: wrap;
      gap: 8px;
    }}

    .nav-chip {{
      display: inline-flex;
      align-items: center;
      gap: 6px;
      padding: 5px 11px;
      border: 1px solid var(--border);
      border-radius: 6px;
      background: var(--surface);
      color: var(--text);
      text-decoration: none;
      font-size: 0.84rem;
      transition: background-color 0.15s ease, border-color 0.15s ease;
    }}

    .nav-chip:hover {{
      background: var(--surface-hover);
      border-color: #3a4252;
    }}

    .nav-chip .count {{
      color: var(--text-muted);
      font-size: 0.78rem;
    }}

    .genre {{
      margin-bottom: 36px;
    }}

    .genre-header {{
      display: flex;
      align-items: baseline;
      justify-content: space-between;
      gap: 12px;
      margin-bottom: 12px;
      padding-bottom: 8px;
      border-bottom: 1px solid var(--border);
    }}

    .genre-header h2 {{
      margin: 0;
      font-size: 1.08rem;
      font-weight: 600;
      color: #e6ebf2;
    }}

    .genre-count {{
      font-size: 0.8rem;
      color: var(--text-muted);
      white-space: nowrap;
    }}

    .item-list {{
      display: flex;
      flex-direction: column;
      gap: 10px;
    }}

    .item {{
      padding: 13px 15px;
      border: 1px solid var(--border);
      border-radius: 8px;
      background: var(--surface);
      transition: background-color 0.15s ease;
    }}

    .item:hover {{
      background: var(--surface-hover);
    }}

    .item-title {{
      margin: 0 0 4px;
      font-size: 0.96rem;
      font-weight: 500;
      line-height: 1.45;
    }}

    .item-title a {{
      color: var(--accent);
      text-decoration: none;
      word-break: break-word;
    }}

    .item-title a:hover {{
      text-decoration: underline;
    }}

    .item-title a:visited {{
      color: var(--accent-visited);
    }}

    .item-date {{
      display: block;
      margin-bottom: 6px;
      font-size: 0.78rem;
      color: var(--text-muted);
      font-variant-numeric: tabular-nums;
    }}

    .item-summary {{
      margin: 0;
      font-size: 0.86rem;
      color: #b7c0ce;
      line-height: 1.55;
      display: -webkit-box;
      -webkit-line-clamp: 2;
      -webkit-box-orient: vertical;
      overflow: hidden;
      word-break: break-word;
    }}

    .is-hidden {{
      display: none !important;
    }}

    .genre-actions {{
      display: flex;
      gap: 8px;
      margin-top: 10px;
    }}

    .more-button {{
      flex: 1;
      padding: 10px 14px;
      border: 1px solid var(--border);
      border-radius: 8px;
      background: var(--surface);
      color: var(--text);
      font: inherit;
      font-size: 0.88rem;
      cursor: pointer;
    }}

    .more-button:hover {{
      background: var(--surface-hover);
    }}

    .empty {{
      margin: 0;
      padding: 14px;
      border: 1px dashed var(--border);
      border-radius: 8px;
      color: var(--text-muted);
      font-size: 0.88rem;
    }}

    footer {{
      margin-top: 40px;
      padding-top: 16px;
      border-top: 1px solid var(--border);
      font-size: 0.78rem;
      color: var(--text-muted);
      text-align: center;
    }}

    @media (max-width: 600px) {{
      .container {{
        padding: 18px 12px 40px;
      }}

      h1 {{
        font-size: 1.2rem;
      }}

      .item {{
        padding: 11px 12px;
      }}

      .item-title {{
        font-size: 0.93rem;
      }}
    }}
  </style>
</head>
<body>
  <div class="container">
    <header>
      <h1>{safe_site_title}</h1>
      <p class="subtitle">{safe_site_subtitle}</p>
      <p class="updated">最終更新: {updated_str}</p>
      <nav aria-label="ジャンル一覧">
        {nav_html}
      </nav>
    </header>

    <main>
{sections_html}
    </main>

    <footer>
      Generated locally from public RSS feeds ({updated_str})
    </footer>
  </div>
  <script>
    document.querySelectorAll('.genre').forEach(function (section) {{
      var step = parseInt(section.dataset.step || '20', 10);
      var initial = parseInt(section.dataset.visible || '20', 10);
      var items = Array.from(section.querySelectorAll('.item'));
      var countEl = section.querySelector('.genre-count');
      var moreBtn = section.querySelector('[data-action="more"]');
      var lessBtn = section.querySelector('[data-action="less"]');
      if (!moreBtn) return;
      function render(visible) {{
        visible = Math.min(visible, items.length);
        items.forEach(function (item, i) {{
          item.classList.toggle('is-hidden', i >= visible);
        }});
        section.dataset.visible = String(visible);
        var remaining = items.length - visible;
        countEl.textContent = remaining > 0 ? visible + ' / ' + items.length + '件' : items.length + '件';
        moreBtn.textContent = 'もっと見る（残り' + remaining + '件）';
        moreBtn.classList.toggle('is-hidden', remaining <= 0);
        lessBtn.classList.toggle('is-hidden', visible <= initial);
      }}
      moreBtn.addEventListener('click', function () {{
        render(parseInt(section.dataset.visible, 10) + step);
      }});
      lessBtn.addEventListener('click', function () {{
        render(initial);
        section.scrollIntoView({{ behavior: 'smooth', block: 'start' }});
      }});
    }});
  </script>
</body>
</html>
"""


def load_config(config_path: Path) -> dict[str, Any]:
    with config_path.open("r", encoding="utf-8") as f:
        return json.load(f)


def run(config_path: Path, output_override: Path | None = None) -> int:
    config = load_config(config_path)

    site_title = str(config.get("site_title", "Quiet Info Digest"))
    site_subtitle = str(config.get("site_subtitle", ""))
    user_agent = str(
        config.get("user_agent", "QuietInfoDigest/1.0 (+local-personal-rss-reader; Python-urllib)")
    )
    timeout = float(config.get("timeout_seconds", 15))
    default_max_items = int(config.get("max_items_per_genre", 60))
    default_visible_items = int(config.get("visible_items_per_genre", 20))
    max_summary_length = int(config.get("max_summary_length", 140))

    output_path = output_override or (config_path.parent / config.get("output_file", "index.html"))

    sections: list[dict[str, Any]] = []
    skipped_feeds: list[SkippedFeed] = []
    total_feed_count = 0

    for idx, genre in enumerate(config.get("genres", []), start=1):
        genre_id = str(genre.get("id") or f"genre-{idx}")
        genre_name = str(genre.get("name") or f"ジャンル {idx}")
        keywords = [str(k) for k in genre.get("keywords", [])]
        max_items = int(genre.get("max_items", default_max_items))
        visible_items = int(genre.get("visible_items", default_visible_items))
        feeds = genre.get("feeds", [])

        collected: list[Article] = []

        for feed in feeds:
            total_feed_count += 1
            feed_name = str(feed.get("name") or feed.get("url", "unknown"))
            feed_url = str(feed.get("url") or "").strip()
            filter_enabled = bool(feed.get("filter_by_keywords", True))
            required_keywords = [str(k) for k in feed.get("required_keywords", [])]

            if not is_safe_http_url(feed_url):
                reason = "無効なURL形式"
                skipped_feeds.append(SkippedFeed(genre_name, feed_name, feed_url, reason))
                print(f"[SKIP] {genre_name} / {feed_name}: {reason} ({feed_url})", file=sys.stderr)
                continue

            try:
                xml_text = fetch_feed_xml(feed_url, user_agent=user_agent, timeout=timeout)
                parsed_articles = parse_feed(xml_text, max_summary_length=max_summary_length)
            except urllib.error.HTTPError as e:
                reason = f"HTTP {e.code} {e.reason}"
                skipped_feeds.append(SkippedFeed(genre_name, feed_name, feed_url, reason))
                print(f"[SKIP] {genre_name} / {feed_name}: {reason} ({feed_url})", file=sys.stderr)
                continue
            except urllib.error.URLError as e:
                reason = f"接続エラー ({e.reason})"
                skipped_feeds.append(SkippedFeed(genre_name, feed_name, feed_url, reason))
                print(f"[SKIP] {genre_name} / {feed_name}: {reason} ({feed_url})", file=sys.stderr)
                continue
            except TimeoutError:
                reason = "タイムアウト"
                skipped_feeds.append(SkippedFeed(genre_name, feed_name, feed_url, reason))
                print(f"[SKIP] {genre_name} / {feed_name}: {reason} ({feed_url})", file=sys.stderr)
                continue
            except ET.ParseError as e:
                reason = f"XML解析エラー ({e})"
                skipped_feeds.append(SkippedFeed(genre_name, feed_name, feed_url, reason))
                print(f"[SKIP] {genre_name} / {feed_name}: {reason} ({feed_url})", file=sys.stderr)
                continue
            except Exception as e:
                reason = f"予期しないエラー ({type(e).__name__}: {e})"
                skipped_feeds.append(SkippedFeed(genre_name, feed_name, feed_url, reason))
                print(f"[SKIP] {genre_name} / {feed_name}: {reason} ({feed_url})", file=sys.stderr)
                continue

            if filter_enabled:
                matched = [
                    art
                    for art in parsed_articles
                    if matches_keywords(art, keywords, required_keywords=required_keywords)
                ]
            else:
                matched = parsed_articles

            print(
                f"[OK]   {genre_name} / {feed_name}: 取得 {len(parsed_articles)}件 -> 採用 {len(matched)}件"
            )
            collected.extend(matched)

        unique_articles = deduplicate_articles(collected)[:max_items]
        sections.append(
            {
                "id": genre_id,
                "name": genre_name,
                "articles": unique_articles,
                "visible_items": visible_items,
            }
        )

    generated_at = datetime.datetime.now(JST)
    html_output = render_html(
        site_title=site_title,
        site_subtitle=site_subtitle,
        sections=sections,
        generated_at=generated_at,
    )

    output_path.write_text(html_output, encoding="utf-8")

    print("\n=== 生成完了 ===")
    print(f"出力ファイル: {output_path}")
    for sec in sections:
        print(f"  - {sec['name']}: {len(sec['articles'])}件")
    print(f"フィード結果: 全{total_feed_count}件中 成功 {total_feed_count - len(skipped_feeds)}件 / スキップ {len(skipped_feeds)}件")
    if skipped_feeds:
        print("スキップされたURL:")
        for sf in skipped_feeds:
            print(f"  - [{sf.genre_name}] {sf.feed_name}: {sf.url} ({sf.reason})")

    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="公開RSSフィードから個人用のまとめページ(index.html)を生成します。"
    )
    parser.add_argument(
        "-c",
        "--config",
        type=Path,
        default=Path(__file__).resolve().parent / "config.json",
        help="設定ファイル(JSON)のパス (既定: スクリプトと同じフォルダの config.json)",
    )
    parser.add_argument(
        "-o",
        "--output",
        type=Path,
        default=None,
        help="出力HTMLファイルのパス (省略時は config.json の output_file を使用)",
    )
    args = parser.parse_args()
    return run(config_path=args.config, output_override=args.output)


if __name__ == "__main__":
    raise SystemExit(main())
