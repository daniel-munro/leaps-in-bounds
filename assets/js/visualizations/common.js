// Shared data loading for the visualizations page and families' charts.
// Loads the public export in /data, or one family's part of it, and builds, per constant, its numeric
// history of bounds (discovered in the literature or by a certificate) in
// order with the running lower/upper bounds after each.

const LOWER = 'lower_bound';
const UPPER = 'upper_bound';
const COLORS = { lower: '#2a78d6', upper: '#eb6834', solved: '#1a9e5c', range: '#8794a1', recent: '#8a2fb8' };

// Fractional year; year-only dates sit mid-year, month-only mid-month.
function parseDate(s) {
  if (!s) return null;
  const [y, m, d] = s.split('-').map(Number);
  if (!m) return y + 0.5;
  if (!d) return y + (m - 0.5) / 12;
  const days = new Date(y, m, 0).getDate();
  return y + (m - 1) / 12 + (d - 0.5) / (12 * days);
}

function formatDate(s) {
  if (!s) return 'undated';
  const [y, m, d] = s.split('-');
  if (!m) return y;
  const month = new Date(2000, +m - 1, 1).toLocaleString('en', { month: 'short' });
  return d ? `${+d} ${month} ${y}` : `${month} ${y}`;
}

// Render $...$ segments with KaTeX.
function texToHtml(s) {
  return s.replace(/\$([^$]+)\$/g, (_, tex) => {
    try { return katex.renderToString(tex, { throwOnError: false }); } catch { return tex; }
  });
}

// Bounds too large to compare numerically, such as towers of powers or Knuth's
// up-arrows, have no decimal value. They stand in as this, larger than any
// number, and each counts as an improvement on the one before, as in the data.
const HUGE = Number.MAX_VALUE;

// For updates already in order, sets the running bounds after each (lo, hi),
// with the LaTeX of the bound that set each (loTex, hiTex), whether it tightens
// its side (improves), and whether it first pins the value (solves).
function runningBounds(ups) {
  let lo = -Infinity, hi = Infinity, loTex = null, hiTex = null, solved = false;
  for (const u of ups) {
    const before = u.isLower ? lo : hi;
    const huge = u.v == null;
    const v = huge ? HUGE : u.v;
    if (u.isLower) lo = Math.max(lo, v); else hi = Math.min(hi, v);
    const after = u.isLower ? lo : hi;
    u.improves = after !== before || (huge && after === HUGE);
    if (u.improves) { if (u.isLower) loTex = u.value.latex; else hiTex = u.value.latex; }
    u.lo = lo; u.hi = hi; u.loTex = loTex; u.hiTex = hiTex;
    u.solves = !solved && Number.isFinite(hi - lo) && hi - lo <= 1e-9 * Math.max(1, Math.abs(hi));
    if (u.solves) solved = true;
  }
  return ups;
}

// All the data, or that of one family if its ID is given.
async function loadData(family = null) {
  const load = path => fetch(`${window.SITE_BASEURL || ""}/${path}.json`).then(r => r.json());
  const { history: updates, constants, families, sources } = family
    ? await load(`assets/generated/families/${family}`)
    : Object.fromEntries(await Promise.all(
      ['history', 'constants', 'families', 'sources'].map(async n => [n, await load(`data/${n}`)])));
  const sourceById = new Map(Object.entries(sources));
  const byConst = d3.group(updates, u => u.constant);
  const list = [];
  for (const [id, c] of Object.entries(constants)) {
    const raw = (byConst.get(id) || []).filter(u => u.value);
    // Undated updates come first in the data; keep file order within equal dates.
    const ups = raw.map((u, i) => ({ ...u, i, t: parseDate(u.date), v: u.value.decimal_approx, isLower: u.type === LOWER }))
      .sort((a, b) => ((a.t ?? -Infinity) - (b.t ?? -Infinity)) || a.i - b.i);
    runningBounds(ups);
    for (const u of ups) {
      u.trivial = u.discovery === 'trivial';
      u.viaDate = sourceById.get(u.via)?.date ?? null;
      if (u.discovery_kind === 'certificate') {
        u.sourceName = `Certificate ${u.discovery}`;
      } else {
        const src = sourceById.get(u.discovery) || sourceById.get(u.via);
        u.sourceName = src ? src.string : (u.discovery || u.via || '');
      }
    }
    const dated = ups.filter(u => u.t != null);
    list.push({ id, name: c.name, label: c.label, family: c.family, familyName: families[c.family]?.name ?? c.family, updates: ups, dated });
    for (const u of ups) u.constant = list[list.length - 1];
  }
  // Families in order of first appearance among constants, which is the order of
  // constants/categories.yml.
  const familyOrder = [...new Set(list.map(c => c.family))];
  return { constants: list, familyOrder, families };
}

const tooltip = (() => {
  let el;
  return {
    show(html, event) {
      el ??= d3.select('body').append('div').attr('class', 'viz-tooltip');
      el.html(html).style('display', 'block');
      const { width, height } = el.node().getBoundingClientRect();
      let x = event.clientX + 14, y = event.clientY + 14;
      if (x + width > window.innerWidth - 8) x = event.clientX - width - 14;
      if (y + height > window.innerHeight - 8) y = event.clientY - height - 14;
      el.style('left', `${x}px`).style('top', `${y}px`);
    },
    hide() { el?.style('display', 'none'); },
  };
})();

const constantUrl = id => `${window.SITE_BASEURL || ""}/constants/${id}/`;
const familyUrl = family => `${window.SITE_BASEURL || ""}${family.page}`;

function boundSymbol(u) {
  return u.isLower ? '≥' : '≤';
}
