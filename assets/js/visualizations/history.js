// A constant's history, read from the table of it on the constant's page: a
// chart of its bounds over time, above the table, and a bar in each row with
// the values still possible and what the row's bound ruled out.

const RULED_OUT = { lower: '#e1edfa', upper: '#fde8df' };
const POSSIBLE = '#c3c9cf';

// Positions of the bounds, as percentages from the first lower bound (0) to the
// first upper bound (100). Sets the position before (from) and after (to) each.
// A step's width grows with the square root of its size, plus a minimum, so
// small steps can be told from large ones but the tiniest are still visible.
// Values that span orders of magnitude are compared on a log scale, and if any
// is too large to have a decimal value, all steps are the same size.
function rangePositions(events, scale, exact) {
  const size = scale === 'log' ? Math.log : v => v;
  const sides = [events.filter(e => e.isLower), events.filter(e => !e.isLower)];
  const steps = sides.map(side => side.slice(1).map((e, i) =>
    scale === 'equal' ? 1 : Math.sqrt(Math.abs(size(e.v) - size(side[i].v)))));
  // The range left at the end has a width too, unless its size is unknown
  const [lo, hi] = sides.map(side => side[side.length - 1]);
  const known = exact || (lo && hi && scale !== 'equal');
  const left = known && !exact ? Math.sqrt(Math.max(0, size(hi.v) - size(lo.v))) : 0;
  const count = steps[0].length + steps[1].length + (known && !exact ? 1 : 0);
  const total = d3.sum(steps.flat()) + left;
  const min = Math.min(2, 45 / count);
  const room = 100 - (known ? 0 : 22) - min * count;
  const width = s => min + room * (total ? s / total : 1 / count);
  sides.forEach((side, k) => {
    let x = k === 0 ? 0 : 100;
    side.forEach((e, i) => {
      e.from = x;
      if (i > 0) x += (k === 0 ? 1 : -1) * width(steps[k][i - 1]);
      e.to = x;
    });
  });
}

function drawRangeBars(events, exact) {
  let lo = null, hi = null;
  events.forEach((e, i) => {
    const first = (e.isLower ? lo : hi) === null;
    const loBefore = lo ?? 0, hiBefore = hi ?? 100;
    if (e.isLower) lo = e.to; else hi = e.to;
    const bar = d3.select(e.row).select('td.history-range').append('div').attr('aria-hidden', 'true');
    const piece = (a, b, background) => {
      if (b > a) bar.append('i').style('left', `${a}%`).style('width', `${b - a}%`).style('background', background);
    };
    const line = (x, shift, width, color) => bar.append('i')
      .style('left', `calc(${x}% - ${shift}px)`).style('width', `${width}px`).style('background', color);
    const color = e.isLower ? COLORS.lower : COLORS.upper;
    piece(0, loBefore, RULED_OUT.lower);
    piece(hiBefore, 100, RULED_OUT.upper);
    // A side with no bound yet fades out
    piece(lo ?? 0, hi ?? 100, lo === null ? `linear-gradient(to left, ${POSSIBLE}, transparent)`
      : hi === null ? `linear-gradient(to right, ${POSSIBLE}, transparent)` : POSSIBLE);
    if (first) line(e.to, e.isLower ? 0 : 3, 3, color);
    else piece(Math.min(e.from, e.to), Math.max(e.from, e.to), color);
    if (exact && i === events.length - 1) line(e.to, 2, 5, COLORS.solved);
  });
}

function drawHistoryChart(root, events, scale, exact) {
  root.selectAll('*').remove();
  const dated = events.filter(e => e.t != null);
  if (!dated.length) return;
  const width = root.node().clientWidth, height = 280;
  const margin = { top: 14, right: 12, bottom: 28, left: 12 };
  const plotR = width - margin.right, plotB = height - margin.bottom;

  // Log of years before now, which stretches recent ones, as in the timeline.
  // Undated bounds, which come first, are at the left edge.
  const now = new Date(), tMax = now.getFullYear() + (now.getMonth() + 1) / 12;
  const end = Math.max(tMax, d3.max(dated, e => e.t));
  const tMin = d3.min(dated, e => e.t);
  const f = t => -Math.log(end + 0.35 - t);
  const undated = dated.length < events.length;
  const xDated = d3.scaleLinear().domain([f(tMin), f(end)]).range([margin.left + (undated ? 60 : 0), plotR]);
  const x = e => e.t == null ? margin.left : xDated(f(e.t));

  // Values too large to compare are placed as in the bars
  const height01 = e => scale === 'equal' ? e.to : scale === 'log' ? Math.log(e.v) : e.v;
  let [low, high] = d3.extent(events, height01);
  if (low === high) { low -= 1; high += 1; }
  const yScale = d3.scaleLinear().domain([low, high]).range([plotB - 8, margin.top]);
  const y = e => yScale(height01(e));

  const svg = root.append('svg').attr('width', width).attr('height', height).attr('class', 'viz-svg')
    .attr('role', 'img').attr('aria-label', 'Lower and upper bounds over time, listed in the table below');

  // Years to label: the roundest ones that fit
  const years = [];
  const yearX = yr => xDated(f(yr));
  for (const step of [50, 25, 10, 5, 1]) {
    for (let yr = Math.floor(end / step) * step; yr >= tMin; yr -= step) {
      if (yearX(yr) <= plotR - 10 && yearX(yr) >= margin.left + 10 + (undated ? 50 : 0)
        && years.every(other => Math.abs(yearX(other) - yearX(yr)) >= 42)) years.push(yr);
    }
  }
  svg.append('g').selectAll('line').data(years).join('line')
    .attr('x1', yearX).attr('x2', yearX).attr('y1', 0).attr('y2', plotB).attr('stroke', '#e3e5e8');
  svg.append('g').selectAll('text').data(years).join('text').attr('class', 'viz-tick')
    .attr('x', yearX).attr('y', height - 8).attr('text-anchor', 'middle').text(d => d);
  // A history too recent to have a year to label gets the date it starts instead
  if (!years.length) {
    svg.append('text').attr('class', 'viz-tick').attr('x', xDated(f(tMin)) - 5).attr('y', height - 8)
      .text(formatDate(dated[0].date));
  }
  if (undated) {
    svg.append('text').attr('class', 'viz-tick viz-muted').attr('x', 0).attr('y', height - 8).text('undated');
  }

  // Values still possible, once there are bounds on both sides
  const last = events[events.length - 1];
  const lineEnd = exact ? x(last) : plotR;
  const area = svg.append('g').attr('fill', '#eef0f2').attr('shape-rendering', 'crispEdges');
  let lo = null, hi = null;
  events.forEach((e, i) => {
    if (e.isLower) lo = e; else hi = e;
    const x0 = x(e), x1 = i + 1 < events.length ? x(events[i + 1]) : lineEnd;
    if (lo && hi && x1 > x0) {
      area.append('rect').attr('x', x0).attr('width', x1 - x0)
        .attr('y', y(hi)).attr('height', Math.max(0, y(lo) - y(hi)));
    }
  });

  // Each side's line, in steps, and a single one once they meet
  const step = d3.line().x(d => d[0]).y(d => d[1]).curve(d3.curveStepAfter);
  for (const [side, color] of [[events.filter(e => e.isLower), COLORS.lower], [events.filter(e => !e.isLower), COLORS.upper]]) {
    if (!side.length) continue;
    svg.append('path').attr('fill', 'none').attr('stroke', color).attr('stroke-width', 2)
      .attr('d', step([...side.map(e => [x(e), y(e)]), [lineEnd, y(side[side.length - 1])]]));
  }
  if (exact) {
    svg.append('line').attr('x1', lineEnd).attr('x2', plotR).attr('y1', y(last)).attr('y2', y(last))
      .attr('stroke', COLORS.solved).attr('stroke-width', 3);
  }

  const triangle = d3.symbol().type(d3.symbolTriangle).size(52)();
  const diamond = d3.symbol().type(d3.symbolDiamond).size(80)();
  const solves = e => exact && e === last;
  const marks = svg.append('g').selectAll('path').data(events).join('path')
    .attr('d', e => solves(e) ? diamond : triangle)
    .attr('transform', e => `translate(${x(e)},${y(e)}) rotate(${e.isLower || solves(e) ? 0 : 180})`)
    .attr('fill', e => solves(e) ? COLORS.solved : e.isLower ? COLORS.lower : COLORS.upper)
    .attr('stroke', '#fff').attr('stroke-width', 0.75);

  // Hover: the nearest mark within reach, highlighting its row. Click: go to it,
  // and keep it highlighted once the chart is out of view.
  let clicked = null;
  const delaunay = d3.Delaunay.from(events, x, y);
  const nearest = event => {
    const [mx, my] = d3.pointer(event, svg.node());
    const e = events[delaunay.find(mx, my)];
    return e && Math.hypot(x(e) - mx, y(e) - my) <= 16 ? e : null;
  };
  const highlight = e => {
    for (const other of events) other.row.classList.toggle('active', other === e);
    marks.attr('stroke', d => d === e ? '#212529' : '#fff');
  };
  svg.on('pointermove', event => {
    const e = nearest(event);
    highlight(e ?? clicked);
    svg.style('cursor', e ? 'pointer' : null);
    if (!e) { tooltip.hide(); return; }
    const [, bound] = e.row.cells;
    tooltip.show(`<div class="fw-semibold">${bound.innerHTML}${solves(e) ? ' (exact)' : ''}</div>
      <div>${formatDate(e.date)}</div>
      <div class="viz-tt-src">${e.row.querySelector('.history-discovery').innerHTML}</div>`, event);
  }).on('pointerleave', () => { tooltip.hide(); highlight(clicked); })
    .on('click', event => {
      const e = nearest(event);
      clicked = e;
      highlight(e);
      if (!e) return;
      tooltip.hide();
      e.row.scrollIntoView({ block: 'center' });
    });
}

function drawHistory() {
  const table = document.getElementById('history');
  const exact = 'exact' in table.dataset;
  const events = [...table.tBodies[0].rows].map(row => {
    const v = row.dataset.value === '' ? NaN : Number(row.dataset.value);
    return { row, v, date: row.dataset.date || null, t: parseDate(row.dataset.date), isLower: row.dataset.side === 'lower' };
  });
  const [low, high] = d3.extent(events, e => e.v);
  const scale = events.some(e => !Number.isFinite(e.v)) ? 'equal' : low > 0 && high / low > 1e4 ? 'log' : 'linear';
  rangePositions(events, scale, exact);
  drawRangeBars(events, exact);

  const swatch = color => `<svg width="13" height="11"><rect width="13" height="11" fill="${color}"/></svg>`;
  const mark = side => table.querySelector(`tr[data-side=${side}] .bound-mark`)?.outerHTML;
  d3.select('#history-legend').attr('hidden', null).html([
    mark('lower') && `${mark('lower')}Lower bound`,
    mark('upper') && `${mark('upper')}Upper bound`,
    `${swatch(POSSIBLE)}Still possible`,
    exact && `${swatch(COLORS.solved)}Exact value`,
    { log: 'Log scale', equal: 'Equal steps, since some values are too large to compare' }[scale],
  ].filter(Boolean).map(item => `<span>${item}</span>`).join(''));

  const root = d3.select('#history-chart');
  let width = null;
  new ResizeObserver(() => {
    if (root.node().clientWidth === width) return;
    width = root.node().clientWidth;
    drawHistoryChart(root, events, scale, exact);
  }).observe(root.node());
}

document.addEventListener('DOMContentLoaded', drawHistory);
