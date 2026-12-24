// Ranges: one column per constant, its possible values as a bar that shrinks
// as bounds improve. Positions count improvements, not their size: on each
// side, a constant's improvements are evenly spaced from the edge (its first
// bound) toward the center, which stands for the true value, so the two sides
// can take different-sized steps. A bound equal to the true value (known in
// hindsight) sits at the center; until the true value is known, the last bound
// stops one step short of it. A missing bound runs off the edge. A bar's color
// shows how recently its constant improved, fading to gray over FADE_YEARS.

const FADE_YEARS = 10;

// This chart's dates for undated bounds, so every constant starts unbounded.
// A non-trivial bound with no date of its own takes the date of the survey or
// table that cites it, the latest it could have been known. A trivial bound
// takes the date of its constant's first non-trivial bound or, if it has none,
// its family's. Returns per constant a re-ordered copy of its updates, with
// running bounds recomputed, and t set to the chart date (unplaceable ones dropped).
function chartUpdates(constants) {
  const copies = new Map(constants.map(c => [c, c.updates.map(u => ({
    ...u, chartDated: u.t == null, t: u.t ?? (u.trivial ? null : parseDate(u.viaDate)),
  }))]));
  const firstReal = ups => d3.min(ups.filter(u => !u.trivial && u.t != null), u => u.t);
  const familyFirst = d3.rollup(constants, cs => d3.min(cs, c => firstReal(copies.get(c))), c => c.family);
  const out = new Map();
  for (const c of constants) {
    const ups = copies.get(c);
    const fallback = firstReal(ups) ?? familyFirst.get(c.family) ?? null;
    for (const u of ups) u.t ??= fallback;
    // At a shared date, trivial bounds come first so real ones can improve on them.
    const placed = ups.filter(u => u.t != null).sort((a, b) => (a.t - b.t) || (b.trivial - a.trivial) || a.i - b.i);
    out.set(c, runningBounds(placed));
  }
  return out;
}

// How a bound's date reads in the tooltip.
const chartDateLabel = u => !u.chartDated ? formatDate(u.date)
  : u.trivial ? 'trivial' : u.viaDate ? `undated, cited ${formatDate(u.viaDate)}` : 'undated';

function drawRanges(root, controls, data, opts = {}) {
  root.selectAll('*').remove();
  const cols = [];
  const updatesOf = chartUpdates(data.constants);
  for (const c of data.constants) {
    const updates = updatesOf.get(c);
    if (!updates.length) continue;
    const improving = updates.filter(u => u.improves);
    const lows = improving.filter(u => u.isLower), highs = improving.filter(u => !u.isLower);
    const last = updates[updates.length - 1];
    const solved = Number.isFinite(last.hi - last.lo) && last.hi - last.lo <= 1e-9 * Math.max(1, Math.abs(last.hi));
    // Position of the i-th improvement on a side with n of them, as distance from the edge.
    const step = (i, n) => solved ? (i === n - 1 ? 0.5 : i * 0.5 / (n - 1)) : i * 0.5 / n;
    const pos = new Map();
    lows.forEach((u, i) => pos.set(u, step(i, lows.length)));
    highs.forEach((u, i) => pos.set(u, 1 - step(i, highs.length)));
    // States over time, t = -Infinity for undated. lo/hi are positions, vlo/vhi values.
    const states = [{ t: -Infinity, tLast: -Infinity, lo: -Infinity, hi: Infinity, vlo: -Infinity, vhi: Infinity }];
    let lo = -Infinity, hi = Infinity, tLast = -Infinity;
    for (const u of updates) {
      if (u.improves) tLast = u.t;
      if (pos.has(u)) { if (u.isLower) lo = pos.get(u); else hi = pos.get(u); }
      const t = u.t;
      const s = { t, tLast, lo, hi, vlo: u.lo, vhi: u.hi, tlo: u.loTex, thi: u.hiTex };
      const prev = states[states.length - 1];
      if (prev.t === t) states[states.length - 1] = { ...s, u: [prev.u, u].flat().filter(Boolean) };
      else states.push({ ...s, u: [u] });
    }
    const fin = states[states.length - 1];
    const progress = solved ? 2 : Number.isFinite(fin.hi - fin.lo) ? 1 - (fin.hi - fin.lo) : Number.isFinite(fin.lo) ? fin.lo - 1 : -1 - (1 - fin.hi);
    cols.push({ c, updates, states, progress, family: c.family });
  }
  const byFamily = d3.group(cols, d => d.family);
  const familyOrder = data.familyOrder.filter(g => byFamily.has(g));

  const stateAt = (col, T) => {
    const i = d3.bisector(s => s.t).right(col.states, T) - 1;
    return col.states[Math.max(0, i)];
  };

  // Layout
  const width = root.node().clientWidth;
  // Bottom margin fits the longest family label, rotated below the axis.
  const probe = root.append('svg').append('text').attr('class', 'viz-tick');
  const labelW = d3.max(familyOrder, g => probe.text(byFamily.get(g)[0].c.familyName).node().getComputedTextLength());
  probe.node().parentNode.remove();
  const labelAngle = 55;
  const leader = 24;  // Height of the lines from families to their labels
  const margin = { top: 14, right: 16, bottom: Math.ceil(labelW * Math.sin(Math.PI * labelAngle / 180)) + leader + 20, left: 110 };
  const plotH = 380;
  const height = margin.top + plotH + margin.bottom;
  const gap = 5;
  const colW = (width - margin.left - margin.right - gap * (familyOrder.length - 1)) / cols.length;
  const y = d3.scaleLinear().domain([-0.2, 1.2]).range([margin.top + plotH, margin.top]);
  const clampY = v => y(Math.max(-0.2, Math.min(1.2, v)));

  let sortMode = opts.sort || 'family';
  function layout() {
    let x0 = margin.left;
    for (const g of familyOrder) {
      const cs = byFamily.get(g).slice();
      if (sortMode === 'progress') cs.sort((p, q) => d3.descending(p.progress, q.progress));
      cs.forEach((col, i) => { col.x = x0 + i * colW; });
      byFamily.get(g).x0 = x0; byFamily.get(g).x1 = x0 + cs.length * colW;
      x0 += cs.length * colW + gap;
    }
  }
  layout();

  const svg = root.append('svg').attr('width', width).attr('height', height).attr('class', 'viz-svg');
  const defs = svg.append('defs');
  for (const [id, y1, y2] of [['fade-top', '0%', '100%'], ['fade-bottom', '100%', '0%']]) {
    const g = defs.append('linearGradient').attr('id', id).attr('x1', 0).attr('x2', 0).attr('y1', y1).attr('y2', y2);
    g.append('stop').attr('offset', '0%').attr('stop-color', '#fff').attr('stop-opacity', 1);
    g.append('stop').attr('offset', '100%').attr('stop-color', '#fff').attr('stop-opacity', 0);
  }

  // Reference lines at the original bounds
  const refG = svg.append('g');
  for (const [v, label] of [[0, 'first lower bound'], [0.5, 'true value'], [1, 'first upper bound']]) {
    refG.append('line').attr('x1', margin.left).attr('x2', width - margin.right).attr('y1', y(v)).attr('y2', y(v))
      .attr('stroke', v === 0.5 ? COLORS.solved : '#adb5bd').attr('stroke-opacity', v === 0.5 ? 0.5 : 1).attr('stroke-dasharray', '3 3');
    refG.append('text').attr('x', margin.left - 8).attr('y', y(v)).attr('dy', '0.35em').attr('text-anchor', 'end')
      .attr('class', 'viz-tick viz-muted').text(label);
  }
  refG.append('text').attr('x', margin.left - 8).attr('y', y(1.2) + 6).attr('dy', '0.35em').attr('text-anchor', 'end').attr('class', 'viz-label viz-muted').text('+∞');
  refG.append('text').attr('x', margin.left - 8).attr('y', y(-0.2) - 6).attr('dy', '0.35em').attr('text-anchor', 'end').attr('class', 'viz-label viz-muted').text('−∞');

  const bars = svg.append('g').selectAll('rect').data(cols).join('rect').attr('width', Math.max(1, colW - (colW > 3 ? 1 : 0)));
  const markG = svg.append('g');
  // Fades into the unbounded zones above and below the original range.
  svg.append('rect').attr('x', margin.left).attr('width', width - margin.left - margin.right)
    .attr('y', y(1.2)).attr('height', y(1.06) - y(1.2)).attr('fill', 'url(#fade-top)').style('pointer-events', 'none');
  svg.append('rect').attr('x', margin.left).attr('width', width - margin.left - margin.right)
    .attr('y', y(-0.06)).attr('height', y(-0.2) - y(-0.06)).attr('fill', 'url(#fade-bottom)').style('pointer-events', 'none');

  // Family labels, moved apart where families are narrower than a line of text,
  // each with a line leading to its family. If the chart is too narrow for them
  // all, those that don't fit are left out.
  const labelG = svg.append('g');
  const labelGap = Math.max(13, Math.min(16.5, (width - margin.left - margin.right) / familyOrder.length));
  function labelPositions() {
    const centers = familyOrder.map(g => (byFamily.get(g).x0 + byFamily.get(g).x1) / 2);
    const right = width - margin.right, n = centers.length;
    if ((n - 1) * labelGap > right - margin.left) {
      let last = -Infinity;
      return centers.map(c => { if (c - last < labelGap) return null; last = c; return c; });
    }
    // Merge labels that would overlap into evenly spaced runs centered on their families.
    const runs = [];
    for (const c of centers) {
      let run = { n: 1, sum: c };
      const start = r => Math.max(margin.left, Math.min(right - (r.n - 1) * labelGap, r.sum / r.n - (r.n - 1) * labelGap / 2));
      while (runs.length && start(runs[runs.length - 1]) + runs[runs.length - 1].n * labelGap > start(run)) {
        const prev = runs.pop();
        run = { n: prev.n + run.n, sum: prev.sum + run.sum };
      }
      run.start = start(run);
      runs.push(run);
    }
    return runs.flatMap(r => d3.range(r.n).map(i => r.start + i * labelGap));
  }
  function drawLabels() {
    const xs = labelPositions();
    const sel = labelG.selectAll('g').data(familyOrder).join(enter => {
      const g = enter.append('g').attr('class', 'viz-family');
      g.append('line').attr('stroke', '#adb5bd');
      g.append('path').attr('stroke', '#ced4da').attr('fill', 'none');
      g.append('a').attr('href', g => familyUrl(data.families[g])).append('text').attr('class', 'viz-tick').attr('text-anchor', 'end').attr('dy', '0.35em');
      return g;
    });
    const top = margin.top + plotH + 4;
    sel.select('line').attr('x1', g => byFamily.get(g).x0).attr('x2', g => byFamily.get(g).x1).attr('y1', top).attr('y2', top);
    sel.select('path').attr('d', (g, i) => xs[i] == null ? null : `M${(byFamily.get(g).x0 + byFamily.get(g).x1) / 2},${top}L${xs[i]},${top + leader}`);
    sel.select('text').text(g => byFamily.get(g)[0].c.familyName)
      .attr('display', (g, i) => xs[i] == null ? 'none' : null)
      .attr('transform', (g, i) => `translate(${xs[i] ?? 0},${top + leader + 6}) rotate(${-labelAngle})`);
  }
  drawLabels();

  // Frames
  const allT = [...new Set(cols.flatMap(col => col.states.map(s => s.t)).filter(Number.isFinite))].sort((p, q) => p - q);
  const firstYear = Math.floor(allT[0]), lastYear = Math.floor(allT[allT.length - 1]);
  // Dates grouped so that each step has at least this many improvements.
  const updatesPerStep = 20;
  const improvementsAt = d3.rollup(cols.flatMap(col => col.updates.filter(u => u.improves)), v => v.length, u => u.t);
  const groupT = [];
  let inGroup = 0;
  allT.forEach((t, i) => {
    inGroup += improvementsAt.get(t) || 0;
    if (inGroup >= updatesPerStep || i === allT.length - 1) { groupT.push(t); inGroup = 0; }
  });
  const paces = {
    update: [-Infinity, ...groupT].map(t => ({ T: t, label: t === -Infinity ? 'Before any bounds' : null })),
    year: [{ T: -Infinity, label: 'Before any bounds' }, ...d3.range(firstYear, lastYear + 1).map(yr => ({ T: yr + 1 - 1e-9, label: String(yr) }))],
  };
  // Label update frames with the date of their last updates.
  const dateAt = new Map();
  for (const col of cols) for (const s of col.states) if (s.u && Number.isFinite(s.t)) for (const u of s.u) if (u.date ?? u.viaDate) dateAt.set(s.t, formatDate(u.date ?? u.viaDate));
  for (const f of paces.update) f.label ??= dateAt.get(f.T);

  // The improvements in each frame: after the previous frame's date, up to its own.
  const improvements = cols.flatMap(col => col.updates.filter(u => u.improves).map(u => ({ col, u })));
  for (const fs of Object.values(paces)) {
    for (const f of fs) f.changed = [];
    const byT = d3.bisector(f => f.T);
    for (const d of improvements) fs[byT.left(fs, d.u.t)].changed.push(d);
  }

  let pace = opts.pace || 'year', frames = paces[pace], frame = 0, timer = null, speed = 1;
  let prevT = -Infinity, prevFrame = -1;

  // Bar colors, in half-year shades so that a bar's color changes only now and then.
  const shades = d3.quantize(d3.interpolateLab(COLORS.recent, COLORS.range), 2 * FADE_YEARS + 1);
  const barColor = (s, T) => solved(s) ? COLORS.solved
    : Number.isFinite(s.tLast) ? shades[Math.min(shades.length - 1, Math.floor(2 * (T - s.tLast)))] : COLORS.range;

  // Draws the current frame. With stepping, only the columns that changed since
  // the previous frame are moved, to keep up at high speeds.
  function render(duration, stepping = false) {
    const T = frames[frame].T;
    const changed = frames[frame].changed;
    for (const col of cols) col.s = stateAt(col, T);
    bars.each(function (d) {
      const color = barColor(d.s, T);
      if (color !== d.color) this.setAttribute('fill', d.color = color);
    });
    let sel = bars;
    if (stepping) { const moved = new Set(changed.map(d => d.col)); sel = bars.filter(d => moved.has(d)); }
    sel.interrupt();
    const t = duration ? sel.transition().duration(duration).ease(d3.easeCubicOut) : sel;
    t.attr('x', d => d.x)
      .attr('y', d => clampY(d.s.hi) - (solved(d.s) ? 1.5 : 0))
      .attr('height', d => solved(d.s) ? 3 : Math.max(1, clampY(d.s.lo) - clampY(d.s.hi)));

    showTicker(changed);
    // Markers for bounds that changed, only when moving forward.
    markG.selectAll('*').interrupt().remove();
    if (T > prevT && frame === prevFrame + 1) {
      const tri = d3.symbol().type(d3.symbolTriangle).size(34)();
      markG.selectAll(null).data(changed).join('path').attr('d', tri)
        .attr('fill', d => d.u.solves ? COLORS.solved : d.u.isLower ? COLORS.lower : COLORS.upper)
        .attr('transform', d => {
          const s = d.col.s, v = d.u.isLower ? s.lo : s.hi;
          return `translate(${d.col.x + colW / 2},${clampY(v) + (d.u.isLower ? 7 : -7)}) rotate(${d.u.isLower ? 0 : 180})`;
        })
        .transition().delay(Math.max(150, duration)).duration(Math.max(500, duration * 3)).attr('opacity', 0).remove();
    }
    prevT = T; prevFrame = frame;
    controls.slider.property('value', frame);
    controls.date.text(frames[frame].label);
    const counts = d3.rollup(cols, v => v.length, d => solved(d.s) ? 'exact' : Number.isFinite(d.s.lo) && Number.isFinite(d.s.hi) ? 'bounded' : Number.isFinite(d.s.lo) || Number.isFinite(d.s.hi) ? 'half' : 'none');
    controls.stats.html(`<span><b>${counts.get('exact') || 0}</b> exact</span><span><b>${counts.get('bounded') || 0}</b> bounded</span><span><b>${counts.get('half') || 0}</b> one bound</span><span><b>${counts.get('none') || 0}</b> no bounds yet</span>`);
  }
  const solved = s => s.hi - s.lo <= 1e-9;

  function showTicker(changed) {
    if (!changed.length) { controls.ticker.html('<span class="viz-muted">No improvements</span>'); return; }
    const shown = changed.slice(-3).map(({ col, u }) => `<div>${texToHtml(col.c.name)} ${u.solves ? '=' : boundSymbol(u)} ${texToHtml('$' + u.value.latex + '$')}</div>`).join('');
    const more = changed.length > 3 ? `<div class="viz-muted">and ${changed.length - 3} more</div>` : '';
    controls.ticker.html(shown + more);
  }

  function step() {
    if (frame >= frames.length - 1) { stop(); return; }
    frame++;
    // Frames with no improvements pass quickly.
    const ms = frames[frame].changed.length ? frameMs() : frameMs() / 6;
    const start = performance.now();
    render(ms * 0.9, true);
    timer = setTimeout(step, Math.max(0, ms - (performance.now() - start)));
  }
  const frameMs = () => (pace === 'year' ? 300 : 120) / speed;
  function play() {
    if (frame >= frames.length - 1) { frame = 0; prevT = -Infinity; render(0); }
    timer = setTimeout(step, frameMs());
    controls.play.text('Pause');
  }
  function stop() { clearTimeout(timer); timer = null; controls.play.text('Play'); }

  controls.slider.attr('max', frames.length - 1).on('input', function () {
    stop(); frame = +this.value; render(0);
  });
  controls.play.on('click', () => timer ? stop() : play());

  // Hover
  const colAt = event => {
    const [mx, my] = d3.pointer(event, svg.node());
    return my < margin.top || my > margin.top + plotH ? undefined : cols.find(d => mx >= d.x && mx < d.x + colW);
  };
  // Highlights a family's label and the line to it, and with withBars its columns too.
  let highlighted = null, barsHighlighted = false;
  function highlight(family, withBars = false) {
    if (family === highlighted && withBars === barsHighlighted) return;
    highlighted = family; barsHighlighted = withBars;
    labelG.selectAll('.viz-family').classed('active', g => g === family);
    bars.classed('active', d => withBars && d.family === family);
  }
  const labelAt = event => {
    const el = event.target.closest('.viz-family');
    return el ? d3.select(el).datum() : null;
  };
  labelG.on('focusin', event => highlight(labelAt(event), true)).on('focusout', () => highlight(null));
  svg.on('pointermove', event => {
    const col = colAt(event), label = labelAt(event);
    highlight(col?.family ?? label, !col && label != null);
    svg.style('cursor', col ? 'pointer' : null);
    if (!col) { tooltip.hide(); return; }
    const s = col.s;
    const fmt = (v, tex, inf) => v === HUGE ? texToHtml(`$${tex}$`) : Number.isFinite(v) ? d3.format(',.6~g')(v) : inf;
    const bounds = solved(s) ? `= ${fmt(s.vlo, s.tlo)}` : `${fmt(s.vlo, s.tlo, '−∞')} … ${fmt(s.vhi, s.thi, '+∞')}`;
    const T = frames[frame].T;
    const history = col.updates.filter(u => u.improves).map(u => `<div class="${u.t > T ? 'viz-muted' : ''}">${chartDateLabel(u)}: ${u.solves ? '=' : boundSymbol(u)} $${u.value.latex}$</div>`).join('');
    tooltip.show(`<div class="fw-semibold">${texToHtml(col.c.name)}</div>
      <div class="viz-muted">${col.c.familyName}</div>
      <div>${frames[frame].label}: ${bounds}</div>
      <div class="viz-tt-hist mt-1">${texToHtml(history)}</div>`, event);
  }).on('pointerleave', () => { tooltip.hide(); highlight(null); }).on('click', event => {
    const col = colAt(event);
    if (col) window.location.href = constantUrl(col.c.id);
  });

  frame = opts.T != null ? Math.max(0, d3.bisector(f => f.T).right(frames, opts.T) - 1) : frames.length - 1;
  prevT = frames[frame].T;
  render(0);
  controls.slider.attr('max', frames.length - 1).property('value', frame);

  return {
    setPace(p) {
      stop();
      const T = frames[frame].T, atEnd = frame === frames.length - 1;
      pace = p; frames = paces[p];
      // Stay at the end, or go to the year containing the date, or to the last step by then.
      const byT = d3.bisector(f => f.T);
      frame = atEnd ? frames.length - 1 : p === 'year' ? byT.left(frames, T) : Math.max(0, byT.right(frames, T) - 1);
      controls.slider.attr('max', frames.length - 1);
      prevT = frames[frame].T; render(0);
    },
    setSort(m) { sortMode = m; layout(); drawLabels(); render(500); },
    setSpeed(v) { speed = v; if (timer) { stop(); play(); } },
  };
}
