"""Generate constant and family page templates, constant tables, the hover cards
shown for constants in the tables, the data for families' charts,
contributors' pages, and the search index."""

import json
import os
import pathlib
import re
import unicodedata
import yaml
from html import escape
from typing import Any, Mapping

from plain_text import plain_description, plain_text

def html_for_value(value: Mapping[str, Any] | None) -> str:
    """Generate HTML for a value (details like alt_display are in its card)."""
    if value is None:
        return '$?$'
    return f'${value["latex"]}$'

def preview_description(const: Mapping[str, Any]) -> str:
    """A constant's description for search results and link previews: its
    current bounds, then the first sentence of its description. Any of these
    with LaTeX that can't be written as plain text is left out."""
    parts = []
    exact = const["exact_value"] is not None
    for label, key in [("Value", "exact_value")] if exact else [("Lower bound", "lower_bound"), ("Upper bound", "upper_bound")]:
        value = const[key]
        text = "unknown" if value is None else plain_description(value.get("alt_display") or value["latex"])
        if text:
            parts.append(f"{label}: {text}.")
    first_sentence = re.split(r"(?<=\.)\s+(?=[A-Z$])", const["description"].strip())[0]
    parts.append(plain_description(first_sentence))
    return " ".join(part for part in parts if part)

def last_event(const: Mapping[str, Any], side: str) -> Mapping[str, Any] | None:
    """The latest bound on one side of a constant's history, if any."""
    events = [e for e in const['history'] if e['type'] == f'{side}_bound']
    return events[-1] if events else None

def verified_bracket(const: Mapping[str, Any], side: str) -> str:
    """Generate a bracket for the evidence of a constant's lower ([) or upper
    (]) bound: green if it's verified and was discovered in the literature,
    purple if it's verified and was discovered by a certificate, yellow if
    it's attested, and gray if only a weaker bound is verified."""
    bracket = '[' if side == 'lower' else ']'
    event = last_event(const, side)
    tier = event['evidence']['tier'] if event else None
    if tier == 'attested':
        label = (f"{side.capitalize()} bound {event['value']['latex']} attested by certificate "
                 f"{event['evidence']['certificate']}, checked elsewhere but not here")
        return f'<span class="attested" aria-label="{label}">{bracket}</span>'
    if tier == 'verified':
        new = event['discovery']['kind'] == 'certificate'
        label = f"{side.capitalize()} bound {event['value']['latex']} verified by certificate {event['evidence']['certificate']}"
        label += '; discovered by that certificate' if new else '; discovered in the literature'
        return f'<span class="{"verified-new" if new else "verified-equal"}" aria-label="{label}">{bracket}</span>'
    verified = const[f'verified_{side}_bound']
    if verified is None:
        return '<span></span>'  # Keep the other bracket in its slot
    label = (f"Weaker {side} bound {verified['latex']} verified by certificate "
             f"{const[f'verified_{side}_certificate']}; the current bound isn't verified")
    return f'<span class="verified-weaker" aria-label="{label}">{bracket}</span>'

def verified_brackets(const: Mapping[str, Any]) -> str:
    """Generate the brackets in a cell's corner for its verified bounds."""
    if all(const[f'{side}_bound_evidence'] in (None, 'literature') and const[f'verified_{side}_bound'] is None
           for side in ['lower', 'upper']):
        return ''
    return (
        f'<span class="verified-brackets">{verified_bracket(const, "lower")}'
        f'{verified_bracket(const, "upper")}</span>'
    )

def cell_content(const: Mapping[str, Any]) -> tuple[str, str]:
    """Generate the displayed value or bounds for a constant, with brackets
    for verified bounds, and the CSS class for how well it's known."""
    brackets = verified_brackets(const)
    if const['exact_value'] is not None:
        return f'<span>{html_for_value(const["exact_value"])}</span>{brackets}', 'value-exact'

    lb = f'<span>{html_for_value(const["lower_bound"])}</span>'
    ub = f'<span>{html_for_value(const["upper_bound"])}</span>'
    if const['lower_bound'] is None and const['upper_bound'] is None:
        css_class = 'value-unbounded'
    elif const['lower_bound'] is None or const['upper_bound'] is None:
        css_class = 'value-half-bounded'
    else:
        css_class = 'value-bounded'
    return f"{lb}<br>{ub}{brackets}", css_class

def generate_grid_html(
    family: Mapping[str, Any],
    constants: Mapping[str, Mapping[str, Any]],
) -> str:
    """Generate HTML table for a family with two or more parameters: the
    columns are values of the last, and the rows values of the others, given
    as lists and labeled by display_row_label when there are more than one."""
    *row_params, col_param = family['parameters']
    rows = family['display_rows']
    cols = family['display_columns']
    if len(row_params) == 1:
        rows = [[r] for r in rows]
        row_label = '{' + row_params[0] + '}'
    else:
        row_label = family['display_row_label']
    
    html = [
        '<div class="table-responsive">',
        '  <table class="table table-bordered border-secondary-subtle align-middle constant-grid w-auto">',
        '    <thead>',
        f'      <tr><th scope="col">{row_label.format(**{q: q for q in row_params})}\\{col_param}</th>'
    ]
    
    # Column headers
    for col in cols:
        html.append(f'        <th scope="col">{col}</th>')
    html.append('      </tr>')
    html.append('    </thead>')
    html.append('    <tbody>')
    
    # Table cells
    for r in rows:
        row_values = dict(zip(row_params, r, strict=True))
        html.append(f'      <tr><th scope="row">{row_label.format(**row_values)}</th>')
        for c in cols:
            const_id = family['id_template'].format(**row_values, **{col_param: c})
            
            if const_id not in constants:
                html.append('        <td class="table-secondary"></td>')
                continue
                
            content, cell_class = cell_content(constants[const_id])
            # The link fills the cell and centers its content in one block
            html.append(
                f'        <td class="constant-cell {cell_class}"><a href="/constants/{const_id}" '
                f'class="cell-link"><div>{content}</div></a></td>'
            )
        html.append('      </tr>')
    
    html.extend([
        '    </tbody>',
        '  </table>',
        '</div>'
    ])
    
    return '\n'.join(html) + '\n'

def generate_sequence_html(
    family: Mapping[str, Any],
    constants: Mapping[str, Mapping[str, Any]],
) -> str:
    """Generate HTML for a family with one parameter."""
    param = family['parameters'][0]
    values = []
    value_specs = family['parameter_values']
    for spec in value_specs:
        assert isinstance(spec, list) and len(spec) == 1 # Only one parameter
        spec = spec[0]
        if isinstance(spec, list):
            assert len(spec) == 2
            values.extend(list(range(spec[0], spec[1] + 1)))
        else:
            values.append(spec)

    html = ['<div class="constant-sequence">']

    for v in values:
        const_id = family['id_template'].format(**{param: v})
        
        if const_id not in constants:
            continue
            
        content, box_class = cell_content(constants[const_id])
        html.append(
            f'  <a href="/constants/{const_id}" class="constant-box {box_class}">'
            f'<strong>{v}</strong><br><div class="constant-box-values">{content}</div></a>'
        )

    html.append('</div>')
    return '\n'.join(html) + '\n'

def generate_single_html(
    family: Mapping[str, Any],
    constants: Mapping[str, Mapping[str, Any]],
) -> str:
    """Generate HTML for a family with no parameters."""
    html = ['<div class="constant-sequence">']
    
    content, box_class = cell_content(constants[family['id']])
    html.append(
        f'  <a href="/constants/{family["id"]}" class="constant-box {box_class}">'
        f'<div class="constant-box-values">{content}</div></a>'
    )

    html.append('</div>')
    return '\n'.join(html) + '\n'

def card_value(value: Mapping[str, Any]) -> str:
    """Generate card HTML for a value, with its alternative display if any."""
    html = f'${escape(value["latex"])}$'
    if value.get('alt_display') is not None:
        html += f' <span class="text-muted">({escape(str(value["alt_display"]))})</span>'
    return html

def card_reference(
    const: Mapping[str, Any],
    side: str,
    sources: Mapping[str, Mapping[str, Any]],
) -> str:
    """Generate card HTML for where a constant's lower or upper bound was
    discovered: a source, or a certificate."""
    event = last_event(const, side)
    if event is None:
        return ''
    discovery = event['discovery']
    if discovery['kind'] == 'certificate':
        reference = f"Certificate submitted by {discovery['submitted_by']}"
    elif discovery['id']:
        reference = sources[discovery['id']]['string']
    elif discovery['via']:
        reference = f"via {sources[discovery['via']]['string']}"
    else:
        reference = 'Reference unknown'
    date = f'{event["date"]}, ' if event.get('date') else ''
    return f'<div class="constant-card-source">{escape(date)}{escape(reference)}</div>'

def card_verification(const: Mapping[str, Any], side: str) -> str:
    """Generate card HTML for the best evidence for a constant's lower or
    upper bound, if it's a certificate, colored like its bracket, or for the
    strongest verified bound if it's weaker."""
    event = last_event(const, side)
    if event is None:
        return ''
    evidence = event['evidence']
    kind = 'Lean proof' if evidence['kind'] == 'lean' else 'checked construction'
    implied = (f" (via {card_value(evidence['value'])})" if evidence['value'] is not None else '')
    if evidence['tier'] == 'attested':
        certificate = next(c for c in const['certificates'] if c['id'] == evidence['certificate'])
        return (f'<div><span class="attested">✓</span> Attested{implied} by '
                f'{escape(certificate["attestation"]["by"])}, checked elsewhere</div>')
    if evidence['tier'] == 'verified':
        css_class = 'verified-new' if event['discovery']['kind'] == 'certificate' else 'verified-equal'
        return f'<div><span class="{css_class}">✓</span> Verified by {kind}{implied}</div>'
    verified = const[f'verified_{side}_bound']
    if verified is None:
        return ''
    certificate = next(c for c in const['certificates'] if c['id'] == const[f'verified_{side}_certificate'])
    kind = 'Lean proof' if certificate['kind'] == 'lean' else 'checked construction'
    return f'<div><span class="verified-weaker">✓</span> Verified {card_value(verified)} by {kind}</div>'

def generate_card_html(
    const: Mapping[str, Any],
    sources: Mapping[str, Mapping[str, Any]],
) -> str:
    """Generate the hover card for a constant: its image, name, value or bounds,
    and where they come from."""
    html = ['<div class="constant-card">', '<div class="constant-card-head">']
    if const.get('image'):
        html.append(f'<img src="{escape(const["image"]["path"])}" alt="{escape(const["image"]["alt_text"])}">')
    html.append(f'<div class="constant-card-name">{escape(const["name"])}')
    if const['exact_value'] is not None:
        html.append(f'<div class="constant-card-value">= {card_value(const["exact_value"])}</div>')
    html.extend(['</div>', '</div>', '<dl class="constant-card-bounds">'])

    references = {side: card_reference(const, side, sources) for side in ('lower', 'upper')}
    rows = []
    if const['exact_value'] is not None and references['lower'] == references['upper']:
        # Often one paper settles both bounds, so name it once
        rows.append(('Source', references['lower']))
        references = {'lower': '', 'upper': ''}
    for side in ('lower', 'upper'):
        if const['exact_value'] is not None:
            # The value is in the head, so just say where each bound comes from
            value = ''
        elif const[f'{side}_bound'] is None:
            value = '<div class="text-muted">Unknown</div>'
        else:
            value = f'<div>{card_value(const[f"{side}_bound"])}</div>'
        rows.append((side.capitalize(), value + references[side] + card_verification(const, side)))
    for label, content in rows:
        if content:
            html.append(f'<dt>{label}</dt><dd>{content}</dd>')
    html.extend(['</dl>', '</div>'])
    return ''.join(html)

with open("_data/constants.yml", "r") as file:
    constants = yaml.load(file, Loader=yaml.CSafeLoader)

with open("_data/sources.yml", "r") as file:
    sources = yaml.load(file, Loader=yaml.CSafeLoader)

# Hover cards, loaded by the constants page when first needed
os.makedirs("assets/generated", exist_ok=True)
with open("assets/generated/constant_cards.json", "w") as file:
    json.dump({id: generate_card_html(constant, sources) for id, constant in constants.items()}, file)

os.makedirs("pages/constants", exist_ok=True)

# Remove pages for constants no longer listed, such as those outside a
# narrowed family's range
for path in pathlib.Path("pages/constants").glob("*.md"):
    if path.stem not in constants:
        path.unlink()

# Former IDs of renamed constants, whose old pages redirect to the new ones
with open("constants/redirects.yml", "r") as file:
    former_ids: dict[str, list[str]] = {}
    for old_id, new_id in (yaml.safe_load(file) or {}).items():
        former_ids.setdefault(new_id, []).append(old_id)

for id, constant in constants.items():
    fname = f"pages/constants/{id}.md"
    with open(fname, "w") as file:
        file.write("---\n")
        file.write("layout: constant\n")
        file.write(f"title: {constant['name']}\n")
        file.write(f"plain_title: {json.dumps(plain_text(constant['name']), ensure_ascii=False)}\n")
        file.write(f"description: {json.dumps(preview_description(constant), ensure_ascii=False)}\n")
        file.write(f"permalink: /constants/{id}/\n")
        file.write(f"id: {id}\n")
        if id in former_ids:
            file.write("redirect_from:\n")
            for old_id in former_ids[id]:
                file.write(f"  - /constants/{old_id}/\n")
        file.write("---\n")

with open("_data/families.yml", "r") as file:
    families = yaml.load(file, Loader=yaml.CSafeLoader)

os.makedirs("_includes/constant_tables", exist_ok=True)

for id, family in families.items():
    if family['display_type'] == 'grid':
        html = generate_grid_html(family, constants)
    elif family['display_type'] == 'sequence':
        html = generate_sequence_html(family, constants)
    elif family['display_type'] == 'single':
        family['id'] = id
        html = generate_single_html(family, constants)
    else:
        raise ValueError(f"Unknown display type: {family['display_type']}")
    with open(f"_includes/constant_tables/{id}.html", "w") as file:
        file.write(html)


# Contributors' pages, listing what each contributed. They're written as HTML
# here rather than looped over in Liquid, since the longest lists thousands of
# items, which would slow the build.

def relation(side: str, latex: str) -> str:
    """The relation shown before a bound, or none for a strict bound, whose
    value starts with its own."""
    if latex.startswith((r"\lt", r"\gt")):
        return ""
    return r"\ge " if side == "lower" else r"\le "

def source_link(source_id: str, sources: Mapping[str, Mapping[str, Any]]) -> str:
    """A source's citation, linked to it if it has a DOI or URL."""
    source = sources[source_id]
    href = source.get("doi") or source.get("url")
    text = escape(source["string"])
    return f'<a href="{escape(href)}">{text}</a>' if href else text

def by_family(rows: list[Mapping[str, Any]], family_order: Mapping[str, int],
              constant_order: Mapping[str, int]) -> list[tuple[str, list[Mapping[str, Any]]]]:
    """Rows, each with a constant, grouped by family in the order of the
    categories, and by constant within each."""
    groups: dict[str, list[Mapping[str, Any]]] = {}
    for row in sorted(rows, key=lambda r: constant_order[r["constant"]]):
        groups.setdefault(constants[row["constant"]]["family"], []).append(row)
    return sorted(groups.items(), key=lambda g: family_order.get(g[0], len(family_order)))

def family_lists(rows: list[Mapping[str, Any]], item, family_order, constant_order, count=len) -> str:
    """Rows grouped by family, each family a heading, with the count of its
    rows, and a list of items."""
    html = []
    for family_id, family_rows in by_family(rows, family_order, constant_order):
        html.append(f'<h3 class="h6 mt-3 mb-1"><a href="{families[family_id]["page"]}">{families[family_id]["name"]}</a> '
                    f'<span class="text-muted fw-normal">({count(family_rows):,})</span></h3>')
        html.append('<ul class="first-recorded list-unstyled small">')
        html.extend(f'<li>{item(row)}</li>' for row in family_rows)
        html.append('</ul>')
    return "\n".join(html)

def constant_link(constant_id: str) -> str:
    """A link to a constant's page, by its short name, or its name for a
    constant that's the only one in its family."""
    constant = constants[constant_id]
    return f'<a href="/constants/{constant_id}/">{constant.get("short_name") or constant["name"]}</a>'

def certificate_item(cert: Mapping[str, Any]) -> str:
    """A certificate: its constant, linked to the constant's page, and its
    bound, linked to the certificate."""
    latex = cert["value"]["latex"]
    html = (f'{constant_link(cert["constant"])} '
            f'<a href="{repository}/blob/main/{cert["path"]}" class="text-nowrap">${relation(cert["bound"], latex)}{latex}$</a> '
            f'<span class="text-muted">{cert["date"]}</span>')
    if cert["role"] == "superseded":
        html += ' <span class="badge bg-secondary">Superseded</span>'
    elif cert["role"] == "weaker":
        html += ' <span class="badge bg-secondary">Weaker</span>'
    elif cert["role"] == "discovery" and not cert["current"]:
        html += ' <span class="text-muted">(since improved)</span>'
    if cert["status"] == "attested":
        html += ' <span class="badge bg-attested">Attested</span>'
    return html

def constant_updates_item(constant_updates: list[Mapping[str, Any]]) -> str:
    """Bounds from the literature for one constant: the constant, linked to
    its page, and each bound, linked to its source."""
    bounds = []
    for update in constant_updates:
        latex = update["value"]["latex"]
        side = "lower" if update["type"] == "lower_bound" else "upper"
        source = sources[update["source"]]
        href = source.get("doi") or source.get("url")
        bound = f'${relation(side, latex)}{latex}$'
        bounds.append(f'<a href="{escape(href)}" class="text-nowrap">{bound}</a>' if href else bound)
    return f'{constant_link(constant_updates[0]["constant"])} {", ".join(bounds)}'

def generate_contributor_page(contributor: Mapping[str, Any], items: Mapping[str, list],
                              family_order, constant_order) -> str:
    """A contributor's page: their counts, as on the contributions page, then
    each kind of contribution, listed by family."""
    name = escape(contributor["contributor"])
    github = contributor["github"]
    sections = []  # (id, title, count, html)

    new = [certificates[i] for i in items["new_bounds"]]
    unstudied = [certificates[i] for i in items["unstudied"]]
    if new or unstudied:
        html = ['<p>Certificates that were the discovery of a bound, for a constant with some bound in the literature. '
                'Each was an improvement when it was submitted, whether or not it has since been improved on.</p>']
        html.append(family_lists(new, certificate_item, family_order, constant_order))
        if unstudied:
            html.append(f'<h3 class="h6 mt-4">Constants with no bound in the literature ({len(unstudied)})</h3>')
            html.append('<p class="small">These new bounds, for constants no one has published on, '
                        'aren\'t counted above, since such a constant is easy to be first at.</p>')
            html.append(family_lists(unstudied, certificate_item, family_order, constant_order))
        sections.append(("new-bounds", "New bounds", len(new), "\n".join(html)))

    verified = [certificates[i] for i in items["bounds_verified"]]
    if verified:
        html = ['<p>Certificates for bounds discovered earlier, including those since superseded by a stronger certificate '
                'or weaker than a bound recorded since.</p>',
                family_lists(verified, certificate_item, family_order, constant_order)]
        sections.append(("bounds-verified", "Bounds verified", len(verified), "\n".join(html)))

    sourced = [updates[i] for i in items["bounds_sourced"]]
    if sourced:
        by_constant: dict[str, list[Mapping[str, Any]]] = {}
        for update in sourced:
            by_constant.setdefault(update["constant"], []).append(update)
        grouped = [{"constant": c, "updates": u} for c, u in by_constant.items()]
        html = ['<p>Bounds from the literature that cite sources this contributor added, each linked to its source. '
                'Each constant\'s page gives their dates and sources.</p>',
                family_lists(grouped, lambda row: constant_updates_item(row["updates"]), family_order, constant_order,
                             count=lambda rows: sum(len(row["updates"]) for row in rows))]
        sections.append(("bounds-sourced", "Bounds sourced", len(sourced), "\n".join(html)))

    if items["sources"]:
        counts: dict[str, int] = {}
        for update in sourced:
            counts[update["source"]] = counts.get(update["source"], 0) + 1
        ordered = sorted(items["sources"], key=lambda s: str(sources[s].get("date") or ""), reverse=True)
        html = ['<p>Sources added, most recent first, with the number of bounds that cite each.</p>',
                '<ul class="small">']
        for source_id in ordered:
            n = counts.get(source_id, 0)
            html.append(f'<li>{source_link(source_id, sources)} <span class="text-muted">({n} bound{"" if n == 1 else "s"})</span></li>')
        html.append('</ul>')
        sections.append(("sources", "Sources", len(items["sources"]), "\n".join(html)))

    if items["families"]:
        html = ['<ul class="small">']
        html.extend(f'<li><a href="{families[f]["page"]}">{families[f]["name"]}</a></li>' for f in items["families"])
        html.append('</ul>')
        sections.append(("families", "Families", len(items["families"]), "\n".join(html)))

    out = ["---", "layout: default", f"title: {json.dumps(contributor['contributor'], ensure_ascii=False)}",
           "description: " + json.dumps(f"What {contributor['contributor']} has contributed to Leaps in Bounds.", ensure_ascii=False),
           f"permalink: /contributors/{contributor['slug']}/", "sidebar: section_nav.html", "sections:"]
    for section_id, title, _, _ in sections:
        out.extend([f"  - id: {section_id}", f"    title: {title}"])
    out.extend(["---", "", '{% include section_nav.html style="bar" %}', "{% raw %}"])
    out.append(f'<h1>{name}</h1>')
    links = []
    if github:
        links.append(f'<a href="https://github.com/{github}"><i class="fa-brands fa-github"></i> {github}</a>')
    links.append('<a href="/contributions/#contributors">All contributors</a>')
    out.append(f'<p>{" · ".join(links)}</p>')
    present = {s[0] for s in sections}
    summary = []
    for section_id, title, key in [("new-bounds", "New bounds", "new_bounds"), ("bounds-verified", "Bounds verified", "bounds_verified"),
                                   ("bounds-sourced", "Bounds sourced", "bounds_sourced"), ("sources", "Sources", "sources")]:
        count = f'{contributor[key]:,}'
        value = f'<a href="#{section_id}">{count}</a>' if section_id in present and contributor[key] else count
        summary.append(f'<tr><th class="fw-normal">{title}</th><td class="text-end">{value}</td></tr>')
    out.append('<table class="table table-sm w-auto">' + "".join(summary) + '</table>')
    out.append('<p class="text-muted small">Contributions are credited for finding, recording and checking the data. '
               'The mathematics is credited to the sources cited for each bound. See the '
               '<a href="/contributions/#contributors">contributions page</a> for how each is counted.</p>')
    for section_id, title, count, html in sections:
        out.append(f'<h2 id="{section_id}" class="mt-4">{title} <span class="text-muted fw-normal fs-5">({count:,})</span></h2>')
        out.append(html)
    out.extend(["{% endraw %}", '<script defer src="/assets/js/family_nav.js"></script>', ""])
    return "\n".join(out)

# Families' pages: the layout has most of the page, and the page itself the
# family's recent progress. A family of one constant has none, since the
# constant's page serves.

SHOWN_GROUPS = 8  # The most rows of recent progress on a family's page
SHOWN_BOUNDS = 6  # The most bounds listed in one row

def family_description(family: Mapping[str, Any]) -> str:
    """A family's description for search results and link previews: what the
    page has, then the first sentence of its description, unless it has LaTeX
    that can't be written as plain text."""
    n = family["stats"]["total_constants"]
    first_sentence = re.split(r"(?<=\.)\s+(?=[A-Z$])", family["description"].strip())[0]
    parts = [f"Current lower and upper bounds on {n} constants, and how they have improved over time.",
             plain_description(first_sentence)]
    return " ".join(part for part in parts if part)

def progress_groups(family_constants: Mapping[str, Mapping[str, Any]]) -> list[dict[str, Any]]:
    """A family's dated bounds, newest first, with those discovered on one
    date by one source or certificate contributor together, since they're
    often found many at a time. Each group's bounds are by constant and side,
    with the bound each improved on and whether it's the current one."""
    groups: dict[tuple, dict[str, Any]] = {}
    for constant_id, constant in family_constants.items():
        for side in ("lower", "upper"):
            events = [e for e in constant["history"] if e["type"] == f"{side}_bound"]
            for i, event in enumerate(events):
                if event["date"] is None:
                    continue
                discovery = event["discovery"]
                by = discovery["submitted_by"] if discovery["kind"] == "certificate" else discovery["id"] or discovery["via"]
                key = (str(event["date"]), discovery["kind"], by)
                group = groups.setdefault(key, {"date": key[0], "discovery": discovery, "bounds": {}})
                # Of several bounds for a constant in a group, keep the last, and what it all improved on
                before = group["bounds"].get((constant_id, side))
                previous = before["previous"] if before else events[i - 1]["value"] if i > 0 else None
                group["bounds"][constant_id, side] = {
                    "value": event["value"], "previous": previous, "current": i == len(events) - 1}
    return sorted(groups.values(), key=lambda g: g["date"], reverse=True)

def progress_items(bounds: Mapping[tuple[str, str], Mapping[str, Any]]) -> list[str]:
    """List items for a group's bounds, starting with those that gave a
    constant's exact value."""
    solved, others = [], []
    for (constant_id, side), bound in bounds.items():
        constant, latex = constants[constant_id], bound["value"]["latex"]
        exact = constant["exact_value"] is not None and bound["current"]
        other = bounds.get((constant_id, "upper" if side == "lower" else "lower"))
        if exact and other and other["current"]:
            if side == "lower":  # Both bounds, listed once
                solved.append(f'<span class="text-nowrap">{constant_link(constant_id)} $= {latex}$</span>')
            continue
        change = f'{bound["previous"]["latex"]} \\to {latex}' if bound["previous"] else latex
        item = f'<span class="text-nowrap">{constant_link(constant_id)} ${relation(side, latex)}{change}$</span>'
        # The later of the two bounds is the one that settled the value
        other_date = str((last_event(constant, "upper" if side == "lower" else "lower") or {}).get("date") or "")
        if exact and str(last_event(constant, side)["date"]) >= other_date:
            solved.append(f'{item} <span class="text-muted">(exact)</span>')
        else:
            others.append(item)
    return solved + others

def progress_table(family_constants: Mapping[str, Mapping[str, Any]]) -> str:
    """The table of a family's recent progress."""
    groups = progress_groups(family_constants)
    if not groups:
        return '<p><em>No dated bounds recorded.</em></p>'
    html = ['<div class="table-responsive">', '<table class="table table-sm small">',
            '<thead><tr><th>Date</th><th class="w-50">Bounds</th><th>Discovery</th></tr></thead>', '<tbody>']
    for group in groups[:SHOWN_GROUPS]:
        items = progress_items(group["bounds"])
        shown = "; ".join(items[:SHOWN_BOUNDS])
        if len(items) > SHOWN_BOUNDS:
            shown += f'; <span class="text-muted">and {len(items) - SHOWN_BOUNDS:,} more</span>'
        discovery = group["discovery"]
        if discovery["kind"] == "certificate":
            slug = contributor_slugs[discovery.get("submitted_by_github") or discovery["submitted_by"]]
            reference = f'Certificates by <a href="/contributors/{slug}/">{escape(discovery["submitted_by"])}</a>'
            if len(group["bounds"]) == 1:
                reference = reference.replace("Certificates", "Certificate", 1)
        elif discovery["id"]:
            reference = source_link(discovery["id"], sources)
        elif discovery["via"]:
            reference = f'via {source_link(discovery["via"], sources)}'
        else:
            reference = '<em>Reference unknown</em>'
        html.append(f'<tr><td class="text-nowrap">{group["date"]}</td><td>{shown}</td><td>{reference}</td></tr>')
    html.extend(['</tbody>', '</table>', '</div>'])
    if len(groups) > SHOWN_GROUPS:
        html.append('<p class="text-muted small">Each constant\'s page has its full history.</p>')
    return "\n".join(html)

def chart_data(family_id: str, family_constants: Mapping[str, Mapping[str, Any]]) -> dict[str, Any]:
    """The part of the data in data/ that a family's chart needs, in the same
    form (see loadData in assets/js/visualizations/common.js), since the whole
    is too large to load for one family."""
    history = []
    for constant_id, constant in family_constants.items():
        for event in constant["history"]:
            discovery = event["discovery"]
            history.append({
                "constant": constant_id, "type": event["type"], "date": event["date"],
                "value": {k: event["value"][k] for k in ("latex", "decimal_approx")},
                "discovery_kind": discovery["kind"], "discovery": discovery["id"], "via": discovery["via"],
            })
    cited = {event[key] for event in history for key in ("discovery", "via")}
    return {
        "history": history,
        "constants": {id: {"name": c["name"], "family": family_id, "label": plain_text(c["short_name"])}
                      for id, c in family_constants.items()},
        "families": {family_id: {k: families[family_id][k] for k in ("name", "page")}},
        "sources": {id: {k: sources[id].get(k) for k in ("string", "date")} for id in sorted(cited - {None}) if id in sources},
    }

with open("_data/contributors.yml", "r") as file:
    contributors = yaml.load(file, Loader=yaml.CSafeLoader)
with open("_data/contributor_items.yml", "r") as file:
    contributor_items = yaml.load(file, Loader=yaml.CSafeLoader)
with open("_data/certificates.yml", "r") as file:
    certificates = {cert["id"]: cert for cert in yaml.load(file, Loader=yaml.CSafeLoader)}
with open("_data/updates.yml", "r") as file:
    updates = yaml.load(file, Loader=yaml.CSafeLoader)
with open("_data/categories.yml", "r") as file:
    family_order = {f: i for i, f in enumerate(f for c in yaml.load(file, Loader=yaml.CSafeLoader) for f in c["families"])}
with open("_config.yml", "r") as file:
    repository = yaml.load(file, Loader=yaml.CSafeLoader)["repository"]
constant_order = {c: i for i, c in enumerate(constants)}

contributor_slugs = {c["github"] or c["contributor"]: c["slug"] for c in contributors}

for directory, pattern in [("pages/families", "*.html"), ("assets/generated/families", "*.json")]:
    os.makedirs(directory, exist_ok=True)
    for path in pathlib.Path(directory).glob(pattern):
        path.unlink()
for family_id, family in families.items():
    if not family["parameters"]:
        continue
    family_constants = {id: c for id, c in constants.items() if c["family"] == family_id}
    with open(f"pages/families/{family_id}.html", "w") as file:
        file.write("\n".join([
            "---", "layout: family",
            f"title: {json.dumps(family['name'], ensure_ascii=False)}",
            f"plain_title: {json.dumps(plain_text(family['name']), ensure_ascii=False)}",
            f"description: {json.dumps(family_description(family), ensure_ascii=False)}",
            f"permalink: {family['page']}", f"family: {family_id}",
            "---", "{% raw %}", progress_table(family_constants), "{% endraw %}", ""]))
    with open(f"assets/generated/families/{family_id}.json", "w") as file:
        json.dump(chart_data(family_id, family_constants), file, ensure_ascii=False, separators=(",", ":"))

os.makedirs("pages/contributors", exist_ok=True)
for path in pathlib.Path("pages/contributors").glob("*.html"):
    path.unlink()
for contributor in contributors:
    with open(f"pages/contributors/{contributor['slug']}.html", "w") as file:
        file.write(generate_contributor_page(contributor, contributor_items[contributor["slug"]], family_order, constant_order))

# Index for the search box, loaded when it's first used. A family's keywords are
# its ID and its constants' notation, such as WS, and its category is searched
# with its description. Constants match their family's words too, by its
# position in the list of families.
search_families = {}
for family_id, family in families.items():
    example = next((c["name"] for c in constants.values() if c["family"] == family_id), "")
    notation = re.sub("[0-9]+", " ", unicodedata.normalize("NFKD", plain_text(example)))
    dimension = "dimension dimensions" if "ℝ" in plain_text(example) else ""
    search_families[family_id] = {
        "name": plain_text(family["name"]),
        "url": family["page"],
        "keywords": f"{family_id} {notation} {dimension}".strip(),
        "description": family["category"] + " " + re.sub(r"\$[^$]*\$", " ", family["description"]),
    }
family_position = {family_id: i for i, family_id in enumerate(search_families)}
with open("assets/generated/search.json", "w") as file:
    json.dump({
        "families": list(search_families.values()),
        # A family of one constant has no page of its own, so it's only listed as a family
        "constants": [[id, plain_text(c["name"]), family_position[c["family"]]]
                      for id, c in constants.items() if families[c["family"]]["parameters"]],
        "contributors": [[c["slug"], c["contributor"], c["github"] or ""] for c in contributors],
    }, file, ensure_ascii=False, separators=(",", ":"))
