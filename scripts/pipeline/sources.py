"""Download the sources that pull requests cite, for Claude to read.

Usage, from a checkout of the main branch:
    PYTHONPATH=scripts python -m pipeline.sources --todo TODO.json --output DIR

TODO.json is written by `act.py plan`. For each pull request in it, this writes
DIR/<number>/index.json, which lists the links and what became of them, and
beside it the text of each source, or pictures of its pages if it's a scan.

Links can be to any site, since whoever opened the pull request chose them.
That's safe because this runs before Claude, in a job with no secrets, and does
nothing with what it downloads but turn it into text. If Claude could open any
link itself, text in a pull request might get it to send something to a site of
its author's.
"""

import argparse
import csv
import io
import ipaddress
import json
import pathlib
import re
import socket
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from html.parser import HTMLParser
from typing import Any
from urllib.parse import urljoin, urlsplit

import requests
import yaml

from .github import git, merge_commit

MAX_LINKS = 200
MAX_BYTES = 40_000_000
MAX_CHARS = 2_000_000
# Pages to show of a PDF that has no text
MAX_SCANNED = 30
MAX_REDIRECTS = 8
# For one download, and for all of a pull request's
SECONDS = 90
TOTAL_SECONDS = 600
# Between downloads from one site
PAUSE = 1.0
PAUSES = {"arxiv.org": 3.0, "export.arxiv.org": 3.0}
HEADERS = {"User-Agent": "Mozilla/5.0 (compatible; citation-check/1.0)", "Accept": "text/html,application/pdf,*/*;q=0.8"}

LINK = re.compile(r"https?://(?:(?!\]\()[^\s<>\"'`\\|])+")
TEXT_FILE = re.compile(r"(?:literature|certificates|notes)/.*\.(?:yml|csv|md)")


class Unreadable(Exception):
    """A source couldn't be downloaded or read, for the reason given."""


def links_in(text: str) -> list[str]:
    """The links in text, without the punctuation or Markdown around them, or
    the part after #."""
    found = []
    for link in LINK.findall(text):
        link = link.split("#")[0].rstrip(".,;:!?*_")
        while link.endswith((")", "]")) and link.count(link[-1]) > link.count("(" if link[-1] == ")" else "["):
            link = link[:-1].rstrip(".,;:!?*_")
        found.append(link)
    return found


def added_lines(diff: str) -> dict[str, list[str]]:
    """The lines that a diff adds to each file."""
    result: dict[str, list[str]] = {}
    lines: list[str] = []
    in_hunk = False
    for line in diff.splitlines():
        if line.startswith("diff --git "):
            in_hunk = False
        elif line.startswith("@@"):
            in_hunk = True
        elif not in_hunk and line.startswith("+++ b/"):
            lines = result.setdefault(line[6:].rstrip("\t"), [])
        elif in_hunk and line.startswith("+"):
            lines.append(line[1:])
    return result


def cited_links(added: dict[str, list[str]], sources: dict[str, Any], pull_request: dict[str, Any]) -> list[str]:
    """The links a pull request cites, the most important first: those of the
    sources of bounds it adds, then others in its files, then in its
    description and comments."""
    texts = []
    for path, lines in added.items():
        if path.startswith("literature/bounds/"):
            for row in csv.reader(io.StringIO("\n".join(lines))):
                texts += [json.dumps(sources[key], default=str, ensure_ascii=False) for key in row[3:5] if key in sources]
    texts += ["\n".join(lines) for path, lines in added.items() if TEXT_FILE.fullmatch(path)]
    texts += [pull_request["description"], *(c["text"] for c in pull_request["comments"])]
    return list(dict.fromkeys(link for text in texts for link in links_in(text)))


def check_public(url: str) -> None:
    """Refuse links to this machine or its network."""
    parts = urlsplit(url)
    if parts.scheme not in ("http", "https") or not parts.hostname:
        raise Unreadable("not a web link")
    try:
        found = socket.getaddrinfo(parts.hostname, parts.port or parts.scheme, type=socket.SOCK_STREAM)
    except (OSError, UnicodeError) as e:
        raise Unreadable(f"the site couldn't be found: {e}")
    if not all(ipaddress.ip_address(address[4][0]).is_global for address in found):
        raise Unreadable("not a public address")


def download(url: str) -> tuple[str, str, bytes]:
    """Fetch a link, returning where it led, its content type and content."""
    deadline = time.monotonic() + SECONDS
    # So that a link to a file on GitHub gives the file itself
    url = re.sub(r"^(https://github\.com/[^/]+/[^/]+)/blob/", r"\1/raw/", url)
    with requests.Session() as session:
        for _ in range(MAX_REDIRECTS):
            check_public(url)
            with session.get(url, headers=HEADERS, timeout=30, stream=True, allow_redirects=False) as response:
                if response.is_redirect:
                    url = urljoin(url, response.headers["Location"])
                    continue
                if response.status_code != 200:
                    raise Unreadable(f"the site {urlsplit(url).hostname} answered with status {response.status_code}")
                content = bytearray()
                for chunk in response.iter_content(65536):
                    content += chunk
                    if len(content) > MAX_BYTES:
                        raise Unreadable(f"larger than {MAX_BYTES // 1_000_000} MB")
                    if time.monotonic() > deadline:
                        raise Unreadable("the download took too long")
                kind = response.headers.get("Content-Type", "").split(";")[0].strip().lower()
                return url, kind, bytes(content)
    raise Unreadable("too many redirects")


class Page(HTMLParser):
    """The text of a web page, and the link to its paper, if it gives one in
    the way that Google Scholar asks for."""

    HIDDEN = {"script", "style", "noscript", "template", "svg"}
    BLOCKS = {"p", "div", "br", "li", "tr", "table", "pre", "section", "h1", "h2", "h3", "h4", "h5", "h6"}

    def __init__(self, content: str):
        super().__init__()
        self.parts: list[str] = []
        self.hidden: str | None = None
        self.paper: str | None = None
        self.feed(content)
        self.close()

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        values = dict(attrs)
        if tag == "meta" and values.get("name") == "citation_pdf_url":
            self.paper = self.paper or values.get("content")
        if self.hidden is None and tag in self.HIDDEN:
            self.hidden = tag
        elif tag in self.BLOCKS:
            self.parts.append("\n")
        elif tag in ("td", "th"):
            self.parts.append(" | ")

    def handle_endtag(self, tag: str) -> None:
        if tag == self.hidden:
            self.hidden = None

    def handle_data(self, data: str) -> None:
        if self.hidden is None:
            self.parts.append(data)

    def text(self) -> str:
        lines = (" ".join(line.split()) for line in "".join(self.parts).splitlines())
        return "\n".join(line for line in lines if line)


def read_pdf(content: bytes, stem: pathlib.Path) -> dict[str, Any]:
    """Save a PDF's text, marking where its pages start, or pictures of its
    pages if it has next to no text."""
    with tempfile.TemporaryDirectory() as tmp:
        pdf = pathlib.Path(tmp) / "source.pdf"
        pdf.write_bytes(content)
        try:
            result = subprocess.run(["pdftotext", "-layout", str(pdf), "-"], capture_output=True, timeout=120)
            if result.returncode != 0:
                raise Unreadable("the PDF couldn't be read")
            pages = result.stdout.decode(errors="replace").removesuffix("\f").split("\f")
            if sum(len(page.split()) for page in pages) >= 20 * len(pages):
                text = "\n".join(f"[page {i} of the PDF]\n{page}" for i, page in enumerate(pages, 1))
                return {**save_text(text, stem), "pages": len(pages)}
            subprocess.run(
                ["pdftoppm", "-png", "-gray", "-scale-to", "1500", "-l", str(MAX_SCANNED), str(pdf), str(stem)],
                capture_output=True, timeout=240,
            )
        except subprocess.TimeoutExpired:
            raise Unreadable("the PDF took too long to read")
    images = sorted(path.name for path in stem.parent.glob(f"{stem.name}-*.png"))
    if not images:
        raise Unreadable("the PDF has no text, and its pages couldn't be shown")
    return {"files": images, "pages": len(pages), "note": "a scan, given as pictures of its pages"
            + (f" (the first {MAX_SCANNED} only)" if len(pages) > MAX_SCANNED else "")}


def save_text(text: str, stem: pathlib.Path) -> dict[str, Any]:
    if not text.strip():
        raise Unreadable("the page has no text")
    path = stem.with_suffix(".txt")
    path.write_text(text[:MAX_CHARS])
    return {"files": [path.name], **({"note": "only the start, since it's long"} if len(text) > MAX_CHARS else {})}


def read_source(url: str, stem: pathlib.Path) -> dict[str, Any]:
    """Download a source and save what it says."""
    final, kind, content = download(url)
    if content.startswith(b"%PDF-"):
        return {"led_to": final, **read_pdf(content, stem)}
    if not (kind.startswith("text/") or kind.endswith(("json", "xml")) or b"\0" not in content[:4096]):
        raise Unreadable(f"it's a file of type {kind or 'unknown'}, not text or a PDF")
    text = content.decode(errors="replace")
    if "html" not in kind:
        return {"led_to": final, **save_text(text, stem)}
    page = Page(text)
    result: dict[str, Any] = {"led_to": final}
    if page.paper:
        # The page is usually only the abstract
        paper = urljoin(final, page.paper)
        if urlsplit(final).hostname == "arxiv.org":
            # It gives the latest version, even on the page of an earlier one
            paper = final.replace("/abs/", "/pdf/")
        try:
            paper_url, _, content = download(paper)
            if not content.startswith(b"%PDF-"):
                raise Unreadable("it isn't a PDF")
            result["paper"] = {"led_to": paper_url, **read_pdf(content, stem.with_name(stem.name + "-paper"))}
        except (Unreadable, requests.RequestException) as e:
            result["paper"] = {"link": paper, "error": shorten_error(e)}
    return {**result, **save_text(page.text(), stem)}


def shorten_error(error: Exception) -> str:
    return " ".join(str(error).split())[:300]


def fetch_all(links: list[str], folder: pathlib.Path) -> list[dict[str, Any]]:
    """Download sources, one at a time from each site."""
    folder.mkdir(parents=True, exist_ok=True)
    deadline = time.monotonic() + TOTAL_SECONDS
    entries = [{"link": link} for link in links]
    sites: dict[str, list[int]] = {}
    for i, link in enumerate(links[:MAX_LINKS]):
        try:
            sites.setdefault(urlsplit(link).hostname or "", []).append(i)
        except ValueError:
            entries[i]["error"] = "not a web link"
    for entry in entries[MAX_LINKS:]:
        entry["error"] = f"not tried: more than {MAX_LINKS} links"

    def fetch_site(site: str) -> None:
        for n, i in enumerate(sites[site]):
            if n:
                time.sleep(PAUSES.get(site, PAUSE))
            if time.monotonic() > deadline:
                entries[i]["error"] = "not tried: the other downloads took too long"
                continue
            try:
                entries[i].update(read_source(links[i], folder / f"{i + 1:03}"))
            except Exception as e:
                # Whatever a site sends, the other sources should still be read
                entries[i]["error"] = shorten_error(e) or type(e).__name__

    with ThreadPoolExecutor(8) as pool:
        list(pool.map(fetch_site, sites))
    (folder / "index.json").write_text(json.dumps(entries, indent=1, ensure_ascii=False))
    return entries


def links_of(item: dict[str, Any]) -> list[str]:
    """The links that a pull request cites."""
    git("fetch", "--quiet", "origin", f"pull/{item['number']}/head")
    main = git("rev-parse", "HEAD").strip()
    with tempfile.TemporaryDirectory() as tmp:
        folder = pathlib.Path(tmp).resolve() / "repository"
        try:
            if merge_commit(pathlib.Path.cwd(), folder, main, item["checks"]["head"]):
                raise RuntimeError("it conflicts with main")
            added = added_lines(git("diff", "--no-renames", main, "HEAD", cwd=folder))
            with open(folder / "literature/sources.yml") as file:
                sources = yaml.load(file, Loader=yaml.CSafeLoader)
        finally:
            git("worktree", "remove", "--force", str(folder), check=False)
    return cited_links(added, sources, item["pull_request"])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--todo", type=pathlib.Path, required=True)
    parser.add_argument("--output", type=pathlib.Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for item in json.loads(args.todo.read_text()):
        try:
            entries = fetch_all(links_of(item), args.output / str(item["number"]))
        except (RuntimeError, subprocess.SubprocessError, yaml.YAMLError) as e:
            print(f"::warning::Couldn't get the sources of {item['number']}: {shorten_error(e)}")
            continue
        failed = [e for e in entries if "error" in e]
        print(f"{item['number']}: read {len(entries) - len(failed)} of {len(entries)} links", flush=True)
        for entry in failed:
            print(f"  {entry['link']}: {entry['error']}")


if __name__ == "__main__":
    main()
