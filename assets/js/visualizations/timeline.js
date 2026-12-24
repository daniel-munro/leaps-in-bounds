// Timeline: one row per constant (grouped), one mark per dated bound update.
// With opts.single, for a page about one family, the chart is shorter, its rows
// are labeled with constants instead of families, and its axis starts at the
// decade of the family's first update.

function drawTimeline(root, data, opts = {}) {
  const single = !!opts.single;
  const constants = data.constants.filter(c => c.dated.length);
  const byFamily = d3.group(constants, c => c.family);
  const familyOrder = data.familyOrder.filter(g => byFamily.has(g));

  const width = root.node().clientWidth;
  const margin = { top: 8, right: 16, bottom: 28, left: single ? 110 : 210 };
  const histH = single ? 40 : 64, histGap = 14;
  const rowH = single ? Math.max(1.7, Math.min(16, 340 / constants.length)) : 1.7;
  const minBand = 18, bandGap = 7;

  // Family bands, each constant a row inside its band.
  let y0 = margin.top + histH + histGap;
  const bands = familyOrder.map(g => {
    const cs = byFamily.get(g);
    const h = Math.max(minBand, cs.length * rowH);
    const band = { family: g, name: cs[0].familyName, y: y0, h, cs };
    cs.forEach((c, i) => { c.rowY = y0 + (cs.length === 1 ? h / 2 : (i + 0.5) * h / cs.length); });
    y0 += h + bandGap;
    return band;
  });
  const height = y0 + margin.bottom;

  const points = constants.flatMap(c => c.dated);
  // The axis runs to the end of the latest year with an update. Earlier updates
  // than its start are drawn at its left edge.
  const tMin = single ? Math.floor(d3.min(points, u => u.t) / 10) * 10 : 1870;
  const tMax = Math.floor(d3.max(points, u => u.t)) + 1;
  const plotL = margin.left, plotR = width - margin.right;

  // Two time scales: linear, and log of years before now (stretches recent decades).
  const scales = {
    linear: { f: t => t, tickSteps: [20] },
    log: { f: t => -Math.log(tMax + 1 - t), tickSteps: [50, 25, 10, 5, 1] },
  };
  let mode = 'log';
  const xOf = () => {
    const { f } = scales[mode];
    const s = d3.scaleLinear().domain([f(tMin), f(tMax)]).range([plotL, plotR]);
    return t => s(f(Math.max(tMin, t)));
  };
  let x = xOf();
  // Years to label: the latest, then the roundest ones that fit between those chosen.
  function axisTicks() {
    const chosen = [tMax - 1];
    for (const step of scales[mode].tickSteps) {
      for (let yr = Math.floor((tMax - 1) / step) * step; yr >= tMin; yr -= step) {
        if (chosen.every(c => Math.abs(x(c) - x(yr)) >= 36)) chosen.push(yr);
      }
    }
    return chosen;
  }

  // Years along the top, which stay in view while scrolling down the chart.
  // A single family's chart is short enough to do without them.
  const topAxis = single ? null : root.append('div').attr('class', 'viz-axis-top')
    .append('svg').attr('width', width).attr('height', 22).attr('class', 'viz-svg');

  const svg = root.append('svg').attr('width', width).attr('height', height).attr('class', 'viz-svg');

  // Bands and labels
  const bandG = svg.append('g');
  bandG.selectAll('rect').data(bands).join('rect')
    .attr('x', plotL).attr('width', plotR - plotL).attr('y', b => b.y - 2).attr('height', b => b.h + 4)
    .attr('fill', (b, i) => i % 2 ? '#f6f7f8' : '#fbfbfc');
  if (single) {
    // Every constant, or every few if there isn't room
    const every = Math.ceil(13 / rowH);
    bandG.selectAll('text').data(constants.filter((c, i) => i % every === 0)).join('text')
      .attr('x', plotL - 8).attr('y', c => c.rowY).attr('dy', '0.35em')
      .attr('text-anchor', 'end').attr('class', 'viz-tick').text(c => c.label);
  } else bandG.selectAll('a').data(bands).join('a').attr('href', b => familyUrl(data.families[b.family]))
    .on('click', event => event.stopPropagation())
    .append('text')
    .attr('x', plotL - 8).attr('y', b => b.y + b.h / 2).attr('dy', '0.35em')
    .attr('text-anchor', 'end').attr('class', 'viz-label')
    .text(b => b.name);

  // Axis and gridlines
  const axisG = svg.append('g');
  function drawAxis() {
    const ticks = axisTicks();
    axisG.selectAll('line').data(ticks, d => d).join('line')
      .attr('y1', margin.top + histH).attr('y2', height - margin.bottom)
      .attr('stroke', '#e3e5e8').attr('stroke-width', 1)
      .transition().duration(600).attr('x1', d => x(d)).attr('x2', d => x(d));
    for (const [g, labelY] of [[axisG, height - margin.bottom + 18], [topAxis, 15]].filter(([g]) => g)) {
      g.selectAll('text').data(ticks, d => d).join('text')
        .attr('y', labelY).attr('text-anchor', 'middle').attr('class', 'viz-tick')
        .text(d => d)
        .transition().duration(600).attr('x', d => x(d));
    }
  }

  // Histogram of updates per year, lower stacked under upper. A year with far
  // more than any other would flatten the rest, so its bar is cut short, with a
  // break across it and its count beside it.
  const years = d3.range(tMin, tMax);
  const counts = d3.rollup(points, v => ({ lower: v.filter(u => u.isLower).length, upper: v.filter(u => !u.isLower).length }), u => Math.floor(u.t));
  const hist = years.map(y => ({ y, ...(counts.get(y) || { lower: 0, upper: 0 }) }));
  const [most, second] = hist.map(d => d.lower + d.upper).sort(d3.descending);
  const cut = second > 0 && most > 2 * second;
  const histTop = cut ? second * 1.4 : most, histRef = cut ? second : most;
  for (const d of hist) {
    d.total = d.lower + d.upper;
    d.shown = Math.min(d.total, histTop);
    d.shownLower = d.total ? d.lower * d.shown / d.total : 0;
  }
  const hy = d3.scaleLinear().domain([0, histTop]).range([margin.top + histH, margin.top]);
  const histG = svg.append('g');
  svg.append('text').attr('x', plotL - 8).attr('y', margin.top + histH / 2).attr('dy', '0.35em')
    .attr('text-anchor', 'end').attr('class', 'viz-label viz-muted').text('Updates per year');
  histG.append('line').attr('x1', plotL).attr('x2', plotR).attr('y1', hy(histRef)).attr('y2', hy(histRef))
    .attr('stroke', '#ced4da').attr('stroke-dasharray', '3 3');
  svg.append('text').attr('x', plotL + 4).attr('y', hy(histRef) + 12).attr('class', 'viz-tick viz-muted')
    .text(d3.format(',')(histRef));
  const cutG = svg.append('g');
  function drawHist() {
    const w = d => Math.max(0.5, x(d.y + 1) - x(d.y) - (x(d.y + 1) - x(d.y) > 3 ? 1 : 0));
    histG.selectAll('rect.lo').data(hist).join('rect').attr('class', 'lo').attr('fill', COLORS.lower)
      .attr('y', d => hy(d.shownLower)).attr('height', d => hy(0) - hy(d.shownLower))
      .transition().duration(600).attr('x', d => x(d.y)).attr('width', w);
    histG.selectAll('rect.up').data(hist).join('rect').attr('class', 'up').attr('fill', COLORS.upper)
      .attr('y', d => hy(d.shown)).attr('height', d => hy(d.shownLower) - hy(d.shown))
      .transition().duration(600).attr('x', d => x(d.y)).attr('width', w);
    const cuts = hist.filter(d => d.shown < d.total);
    const breakY = margin.top + 10;
    cutG.selectAll('line').data(cuts).join('line').attr('stroke', '#fff').attr('stroke-width', 3)
      .attr('y1', breakY).attr('y2', breakY)
      .transition().duration(600).attr('x1', d => x(d.y) - 1).attr('x2', d => x(d.y) + w(d) + 1);
    cutG.selectAll('text').data(cuts).join('text').attr('class', 'viz-tick').attr('text-anchor', 'end')
      .attr('y', margin.top + 9).text(d => `${d3.format(',')(d.total)} in ${d.y}`)
      .transition().duration(600).attr('x', d => x(d.y) - 5);
  }

  // Lifelines: faint line from a constant's first to last dated update.
  const lifeG = svg.append('g').attr('stroke', '#c9ced4').attr('stroke-width', 0.6);
  // Marks
  const tri = d3.symbol().type(d3.symbolTriangle).size(26)();
  const diamond = d3.symbol().type(d3.symbolDiamond).size(46)();
  const markG = svg.append('g');
  const markOrder = points.slice().sort((a, b) => a.solves - b.solves);
  const marks = markG.selectAll('path').data(markOrder).join('path')
    .attr('d', u => u.solves ? diamond : tri)
    .attr('fill', u => u.solves ? COLORS.solved : u.isLower ? COLORS.lower : COLORS.upper)
    .attr('fill-opacity', u => u.improves ? 0.85 : 0.35)
    .attr('stroke', '#fff').attr('stroke-width', 0.5);

  function place(animate) {
    const sel = animate ? marks.transition().duration(600) : marks;
    sel.attr('transform', u => `translate(${x(u.t)},${u.constant.rowY}) rotate(${u.isLower ? 0 : 180})`);
    const ls = lifeG.selectAll('line').data(constants.filter(c => c.dated.length > 1)).join('line')
      .attr('y1', c => c.rowY).attr('y2', c => c.rowY);
    (animate ? ls.transition().duration(600) : ls)
      .attr('x1', c => x(c.dated[0].t)).attr('x2', c => x(c.dated[c.dated.length - 1].t));
    drawAxis(); drawHist();
    delaunay = d3.Delaunay.from(points, u => x(u.t), u => u.constant.rowY);
  }
  let delaunay;
  place(false);

  // Hover: nearest mark within reach, highlighting its constant's row.
  const hl = svg.append('g').style('pointer-events', 'none');
  svg.on('pointermove', event => {
    const [mx, my] = d3.pointer(event);
    const i = delaunay.find(mx, my);
    const u = points[i];
    if (!u || Math.hypot(x(u.t) - mx, u.constant.rowY - my) > 14) { tooltip.hide(); hl.selectAll('*').remove(); svg.style('cursor', null); return; }
    const c = u.constant;
    svg.style('cursor', 'pointer');
    hl.selectAll('line').data([c]).join('line').attr('x1', plotL).attr('x2', plotR)
      .attr('y1', c.rowY).attr('y2', c.rowY).attr('stroke', '#212529').attr('stroke-width', 0.8).attr('stroke-opacity', 0.5);
    hl.selectAll('circle').data(c.dated).join('circle').attr('cx', d => x(d.t)).attr('cy', c.rowY).attr('r', 5)
      .attr('fill', 'none').attr('stroke', '#212529').attr('stroke-width', d => d === u ? 1.6 : 0.6);
    const history = c.dated.map(d => `<div class="${d === u ? 'fw-semibold' : ''}">${formatDate(d.date)}: ${boundSymbol(d)} $${d.value.latex}$${d.solves ? ' (exact)' : ''}</div>`).join('');
    tooltip.show(`<div class="fw-semibold">${texToHtml(c.name)}</div>
      <div class="viz-tt-src">${u.sourceName}</div>
      <div class="viz-tt-hist">${texToHtml(history)}</div>`, event);
  }).on('pointerleave', () => { tooltip.hide(); hl.selectAll('*').remove(); });
  svg.on('click', event => {
    const [mx, my] = d3.pointer(event);
    const u = points[delaunay.find(mx, my)];
    if (u && Math.hypot(x(u.t) - mx, u.constant.rowY - my) <= 14) window.location.href = constantUrl(u.constant.id);
  });

  return {
    setScale(m) { mode = m; x = xOf(); place(true); },
  };
}
