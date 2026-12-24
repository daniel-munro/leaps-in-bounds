"""Generate the site's feed (/feed.xml, in Atom format): a summary of each
week's new bounds, by family. Bounds are often added by the hundred, so an
entry for each would be too many to follow.

A week's entry appears in the first build after the week ends (Sunday, in
UTC). Bounds are in the week they were discovered, as in the histories, so one
added later goes in its earlier week's entry, which feed readers may not show
again.

Jekyll copies the file to the site as it is. It has to be in the top directory:
the minima theme loads jekyll-feed, which makes its own feed, of blog posts,
unless there's a feed.xml there.
"""

import datetime
import yaml
from html import escape
from typing import Any, Mapping

from plain_text import plain_description, plain_text

WEEKS = 10  # The number of latest weeks in the feed
SHOWN = 10  # The most bounds listed for one family in one week

def week_start(date: Any) -> datetime.date | None:
    """The Monday of a date's week, or None if it isn't a full date."""
    try:
        day = datetime.date.fromisoformat(str(date))
    except ValueError:
        return None
    return day - datetime.timedelta(days=day.weekday())

def weekly_bounds(constants: Mapping[str, Mapping[str, Any]]) -> dict[datetime.date, dict[str, list[dict[str, Any]]]]:
    """New bounds by week and family. If a bound was improved more than once
    in a week, only the last is given, with the bound before that week.
    Constants with no bound in the literature are left out, as they are from
    the contributions page (see in_literature in process_data.py)."""
    weeks: dict[datetime.date, dict[str, list[dict[str, Any]]]] = {}
    for constant_id, constant in constants.items():
        if all(update["source"] == "trivial" for update in constant["updates"]):
            continue
        for side in ("lower", "upper"):
            previous = None
            rows: dict[datetime.date, dict[str, Any]] = {}
            for event in constant["history"]:
                if event["type"] != f"{side}_bound":
                    continue
                week = week_start(event["date"])
                if week is not None:
                    before = rows[week]["previous"] if week in rows else previous
                    rows[week] = {"constant": constant_id, "side": side, "event": event, "previous": before}
                previous = event["value"]
            for week, row in rows.items():
                weeks.setdefault(week, {}).setdefault(constant["family"], []).append(row)
    return weeks

def value_text(value: Mapping[str, Any]) -> str:
    """A value as plain text, or as LaTeX if it can't be written that way."""
    return plain_description(value["alt_display"] or value["latex"]) or value["latex"]

def bound_item(row: Mapping[str, Any], constants, sources, site: Mapping[str, Any]) -> str:
    """A list item for a new bound: its constant, linked to its page, the
    bound, the one it improved on, and its source or certificate."""
    constant, event = constants[row["constant"]], row["event"]
    text = value_text(event["value"])
    if not text.startswith(("<", ">")):
        text = f"{'≥' if row['side'] == 'lower' else '≤'} {text}"
    name = plain_text(constant.get("short_name") or constant["name"])
    was = f"was {value_text(row['previous'])}" if row["previous"] else "first recorded"
    discovery = event["discovery"]
    if discovery["kind"] == "certificate":
        cert = next(c for c in constant["certificates"] if c["id"] == discovery["id"])
        attested = ", attested" if cert["status"] == "attested" else ""
        reference = (f'<a href="{escape(site["repository"])}/blob/main/{escape(cert["path"])}">certificate</a> '
                     f'by {escape(cert["submitted_by"])}{attested}')
    elif discovery["id"]:
        source = sources[discovery["id"]]
        href = source.get("doi") or source.get("url")
        reference = escape(source["string"])
        if href:
            reference = f'<a href="{escape(href)}">{reference}</a>'
    else:
        reference = "reference unknown"
    return (f'<li><a href="{site["url"]}/constants/{row["constant"]}/">{escape(name)}</a> {escape(text)} '
            f'({escape(was)}): {reference}</li>')

def count(n: int, noun: str, plural: str) -> str:
    return f"{n:,} {noun if n == 1 else plural}"

def week_entry(week: datetime.date, by_family: Mapping[str, list[dict[str, Any]]], family_order: list[str],
               constants, families, sources, site: Mapping[str, Any]) -> str:
    """The feed entry for a week that has ended."""
    end = week + datetime.timedelta(days=6)
    dates = f"{week:%B} {week.day} to {end:%B} {end.day}, {end.year}"
    total = sum(len(rows) for rows in by_family.values())
    html = []
    for family_id in sorted(by_family, key=family_order.index):
        # Improvements first, then the first bounds recorded for a constant
        rows = sorted(by_family[family_id], key=lambda row: row["previous"] is None)
        link = f'{site["url"]}{families[family_id]["page"]}'
        html.append(f'<h3><a href="{link}">{escape(plain_text(families[family_id]["name"]))}</a> ({len(rows):,})</h3>')
        html.append("<ul>")
        html.extend(bound_item(row, constants, sources, site) for row in rows[:SHOWN])
        if len(rows) > SHOWN:
            html.append(f'<li><a href="{link}">and {len(rows) - SHOWN:,} more</a></li>')
        html.append("</ul>")
    published = f"{week + datetime.timedelta(days=7)}T00:00:00Z"
    return f"""  <entry>
    <title>{count(total, "new bound", "new bounds")} in {count(len(by_family), "family", "families")}, {dates}</title>
    <id>tag:leapsinbounds.org,2026:new-bounds/{week}</id>
    <link rel="alternate" type="text/html" href="{site["url"]}/contributions/#latest-discoveries"/>
    <published>{published}</published>
    <updated>{published}</updated>
    <content type="html">{escape("".join(html))}</content>
  </entry>"""

def generate_feed(constants, families, categories, sources, site: Mapping[str, Any], today: datetime.date) -> str:
    this_week = week_start(today)
    weeks = weekly_bounds(constants)
    ended = sorted((week for week in weeks if week < this_week), reverse=True)[:WEEKS]
    family_order = [family_id for category in categories for family_id in category["families"]]
    entries = [week_entry(week, weeks[week], family_order, constants, families, sources, site) for week in ended]
    updated = ended[0] + datetime.timedelta(days=7)
    return f"""<?xml version="1.0" encoding="utf-8"?>
<feed xmlns="http://www.w3.org/2005/Atom">
  <title>{escape(site["title"])}: new bounds each week</title>
  <subtitle>New lower and upper bounds on mathematical constants, from the literature and from certificates submitted here</subtitle>
  <id>{site["url"]}/feed.xml</id>
  <link rel="self" type="application/atom+xml" href="{site["url"]}/feed.xml"/>
  <link rel="alternate" type="text/html" href="{site["url"]}/"/>
  <updated>{updated}T00:00:00Z</updated>
  <author><name>{escape(site["title"])}</name></author>
{chr(10).join(entries)}
</feed>
"""

def load(path: str) -> Any:
    with open(path, "r") as file:
        return yaml.load(file, Loader=yaml.CSafeLoader)

if __name__ == "__main__":
    feed = generate_feed(load("_data/constants.yml"), load("_data/families.yml"), load("_data/categories.yml"),
                         load("_data/sources.yml"), load("_config.yml"),
                         datetime.datetime.now(datetime.timezone.utc).date())
    with open("feed.xml", "w") as file:
        file.write(feed)
