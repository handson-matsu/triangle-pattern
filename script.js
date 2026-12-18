"use strict";

const $ = selector => document.querySelector(selector);
const all = selector => [...document.querySelectorAll(selector)];
const board = $("#board");
const preview = $("#preview");
const art = $("#art");
const overlays = $("#overlays");
const width = 960;
const height = 600;
const tau = 2 * Math.PI;
const colors = [
  ["赤", "#ff8087"], ["青", "#719cf4"], ["水色", "#83daf6"], ["黄", "#ffe175"],
  ["緑", "#84d89a"], ["オレンジ", "#ffb56d"], ["ピンク", "#f6a8ce"], ["紫", "#baa3f2"]
];
const marks = { edges: false, angles: false, right: false, outline: true };
let kind = "equilateral";
let size = 132;
const shapeRatios = [120, 72, 45, 40, 36, 30].map(degrees =>
  .5 / Math.tan(degrees * Math.PI / 360));
let ratio = shapeRatios[2];
let freeShape = false;
let monochrome = true;
let color = 2;
let pieces = [];
let selected = null;
let nextId = 1;
let started = false;
let snapEnabled = true;
let drag;
let apexDrag;
let cue;
let exportUrl;
let exportFile;
let exportVersion = 0;
let exportSequence = 0;
const past = [];
const future = [];

const clamp = (value, min, max) => Math.min(max, Math.max(min, value));
const point = (x, y) => ({ x, y });
const add = (a, b) => point(a.x + b.x, a.y + b.y);
const sub = (a, b) => point(a.x - b.x, a.y - b.y);
const scale = (p, n) => point(p.x * n, p.y * n);
const length = p => Math.hypot(p.x, p.y);
const direction = p => Math.atan2(p.y, p.x);
const normalAngle = angle => Math.atan2(Math.sin(angle), Math.cos(angle));
const rotate = (p, a) => point(p.x * Math.cos(a) - p.y * Math.sin(a), p.x * Math.sin(a) + p.y * Math.cos(a));
const midpoint = (a, b) => scale(add(a, b), .5);
const verticesText = vertices => vertices.map(p => `${p.x},${p.y}`).join(" ");
const current = () => pieces.find(piece => piece.id === selected);

function geometry(type = kind, base = size, aspect = ratio) {
  let vertices;
  if (type === "right") {
    vertices = [point(0, -base), point(base, 0), point(0, 0)];
  } else {
    const altitude = base * (type === "equilateral" ? Math.sqrt(3) / 2 : aspect);
    vertices = [point(0, -altitude), point(base / 2, 0), point(-base / 2, 0)];
  }
  const center = scale(vertices.reduce(add), 1 / 3);
  return vertices.map(vertex => sub(vertex, center));
}

function world(piece, local = geometry()) {
  return local.map(vertex => add(rotate(vertex, piece.angle), piece));
}

function bounds(vertices) {
  return {
    left: Math.min(...vertices.map(p => p.x)), right: Math.max(...vertices.map(p => p.x)),
    top: Math.min(...vertices.map(p => p.y)), bottom: Math.max(...vertices.map(p => p.y))
  };
}

function trianglesOverlap(a, b) {
  // A separating axis, or contact along one, means the interiors are disjoint.
  const tolerance = 1e-7;
  for (const triangle of [a, b]) {
    for (let i = 0; i < 3; i++) {
      const edge = sub(triangle[(i + 1) % 3], triangle[i]);
      const axis = scale(point(-edge.y, edge.x), 1 / length(edge));
      const project = vertex => vertex.x * axis.x + vertex.y * axis.y;
      const pa = a.map(project);
      const pb = b.map(project);
      if (Math.max(...pa) <= Math.min(...pb) + tolerance ||
          Math.max(...pb) <= Math.min(...pa) + tolerance) return false;
    }
  }
  return true;
}

function overlapsAnother(piece) {
  const vertices = world(piece);
  return pieces.some(other => other.id !== piece.id && trianglesOverlap(vertices, world(other)));
}

function constrain(piece) {
  const b = bounds(geometry().map(vertex => rotate(vertex, piece.angle)));
  return { ...piece, x: clamp(piece.x, 0 - b.left, width - b.right), y: clamp(piece.y, 0 - b.top, height - b.bottom) };
}

function svgElement(tag, attrs, parent) {
  const node = document.createElementNS("http://www.w3.org/2000/svg", tag);
  for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value);
  parent.append(node);
  return node;
}

function line(parent, a, b, attrs = {}) {
  return svgElement("path", { d: `M${a.x} ${a.y}L${b.x} ${b.y}`, ...attrs }, parent);
}

function paintTriangle(parent, vertices, fill, options) {
  svgElement("polygon", {
    points: verticesText(vertices), fill: monochrome ? "#fff" : fill,
    stroke: monochrome ? "#000" : options.outline ? "#243d53" : "none",
    "stroke-width": 2.5, "stroke-linejoin": "round"
  }, parent);
  if (!options.edges && !options.angles && !options.right) return;
  const pen = { fill: "none", stroke: monochrome ? "#000" : "#243044", "stroke-width": 2.6, "stroke-linecap": "round" };
  const vectors = vertices.map((vertex, i) => sub(vertices[(i + 1) % 3], vertex));
  const lengths = vectors.map(length);
  const corners = vertices.map((vertex, i) => {
    const a = scale(vectors[i], 1 / lengths[i]);
    const previous = (i + 2) % 3;
    const b = scale(vectors[previous], -1 / lengths[previous]);
    return { a, b, cosine: a.x * b.x + a.y * b.y };
  });
  const repeats = (values, i) => values.some((value, j) => i !== j && Math.abs(value - values[i]) < 1e-7);
  vertices.forEach((vertex, i) => {
    if (options.edges && repeats(lengths, i)) {
      const middle = midpoint(vertex, vertices[(i + 1) % 3]);
      const tick = scale(point(-vectors[i].y, vectors[i].x), 5 / lengths[i]);
      line(parent, sub(middle, tick), add(middle, tick), pen);
    }
    const { a, b, cosine } = corners[i];
    const isRight = Math.abs(cosine) < 1e-7;
    if (options.right && isRight) {
      const p = add(vertex, scale(a, 11));
      const q = add(vertex, scale(b, 11));
      svgElement("polyline", { points: verticesText([p, add(p, scale(b, 11)), q]), ...pen }, parent);
    }
    if (options.angles && repeats(corners.map(corner => corner.cosine), i)) {
      const radius = Math.min(19, lengths[i] * .24, lengths[(i + 2) % 3] * .24);
      const p = add(vertex, scale(a, radius));
      const q = add(vertex, scale(b, radius));
      const sweep = a.x * b.y - a.y * b.x > 0 ? 1 : 0;
      svgElement("path", { d: `M${p.x} ${p.y}A${radius} ${radius} 0 0 ${sweep} ${q.x} ${q.y}`, ...pen }, parent);
    }
  });
}

function screenScale(svg) {
  return svg.getScreenCTM()?.a || 1;
}

function renderBoard() {
  art.replaceChildren();
  overlays.getAnimations().forEach(animation => animation.cancel());
  overlays.replaceChildren();
  for (const piece of pieces) {
    const group = svgElement("g", { class: "piece", "data-id": piece.id }, art);
    paintTriangle(group, world(piece), colors[piece.color][1], marks);
  }
  const piece = current();
  if (!piece) return;
  const vertices = world(piece);
  const unit = 1 / screenScale(board);
  svgElement("polygon", {
    points: verticesText(vertices), fill: "none", stroke: "#075b50",
    "stroke-width": 3 * unit, "stroke-dasharray": `${5 * unit} ${3 * unit}`, "pointer-events": "none"
  }, overlays);
  const b = bounds(vertices);
  const radius = 22 * unit;
  const gap = 28 * unit;
  const candidates = [
    [point(piece.x, b.top - gap), point(piece.x, b.top)],
    [point(piece.x, b.bottom + gap), point(piece.x, b.bottom)],
    [point(b.right + gap, piece.y), point(b.right, piece.y)],
    [point(b.left - gap, piece.y), point(b.left, piece.y)]
  ];
  let [handle, anchor] = candidates.find(([p]) =>
    p.x >= radius && p.x <= width - radius && p.y >= radius && p.y <= height - radius
  ) ?? candidates[0];
  if (drag?.mode === "rotate") {
    const turn = piece.angle - drag.base.angle;
    handle = add(piece, rotate(drag.handle, turn));
    anchor = add(piece, rotate(drag.anchor, turn));
  }
  line(overlays, anchor, handle, { stroke: "#087667", "stroke-width": 2 * unit, "pointer-events": "none" });
  const knob = svgElement("g", { class: "handle", "data-rotate": "",
    "data-x": handle.x, "data-y": handle.y, "data-ax": anchor.x, "data-ay": anchor.y,
    transform: `translate(${handle.x} ${handle.y}) scale(${unit})` }, overlays);
  svgElement("circle", { r: 21, fill: "#fff", stroke: "#087667", "stroke-width": 2 }, knob);
  svgElement("path", {
    d: "M7 -5A9 9 0 1 0 8 4M8 -11V-4H1", fill: "none", stroke: "#075b50",
    "stroke-width": 2.5, "stroke-linecap": "round", "stroke-linejoin": "round", "pointer-events": "none"
  }, knob);
  if (cue?.length === 2) line(overlays, ...cue, { stroke: "#087667", "stroke-width": 5 * unit, "pointer-events": "none" });
  if (cue?.length === 1) svgElement("circle", { cx: cue[0].x, cy: cue[0].y, r: 6 * unit, fill: "#fff", stroke: "#087667", "stroke-width": 3 * unit, "pointer-events": "none" }, overlays);
}

const previewScale = .49;
function renderPreview() {
  preview.replaceChildren();
  const isosceles = kind === "isosceles";
  const previewBaseline = isosceles ? 190 : 134;
  preview.classList.toggle("isosceles", isosceles);
  preview.setAttribute("viewBox", isosceles ? "0 0 240 210" : "0 0 240 166");
  const local = geometry();
  const bottom = bounds(local).bottom;
  const centerX = kind === "right" ? midpoint(local[0], local[1]).x : 0;
  const vertices = local.map(p => point(120 + (p.x - centerX) * previewScale, previewBaseline + (p.y - bottom) * previewScale));
  if (kind === "isosceles" && !started) {
    line(preview, point(120, 18), point(120, previewBaseline + 8), { stroke: "#8ea8b9", "stroke-dasharray": "4 4" });
  }
  paintTriangle(preview, vertices, colors[current()?.color ?? color][1], { outline: true });
  if (kind !== "isosceles" || started) return;
  const p = vertices[0];
  const handle = svgElement("g", {
    class: "apex", "data-apex": "", role: "slider", tabindex: "0",
    "aria-label": "頂点の高さ", "aria-valuemin": "0", "aria-valuemax": "100",
    "aria-valuenow": Math.round(100 * (ratio - shapeRatios[0]) / (shapeRatios.at(-1) - shapeRatios[0])), "aria-orientation": "vertical",
    transform: `translate(${p.x} ${p.y})`
  }, preview);
  svgElement("circle", { r: 25, fill: "transparent" }, handle);
  svgElement("circle", { r: 14, fill: "#fff", stroke: "#087667", "stroke-width": 2.5 }, handle);
  svgElement("path", { d: "M0 -8V8M-4 -4L0 -8 4 -4M-4 4L0 8 4 4", fill: "none", stroke: "#075b50", "stroke-width": 2, "pointer-events": "none" }, handle);
}

function renderPalette() {
  all(".swatch").forEach(button => {
    const active = Number(button.dataset.color) === (current()?.color ?? color);
    button.setAttribute("aria-pressed", active);
    button.textContent = active ? "✓" : "";
  });
}

function render() {
  all("[data-kind]").forEach(button => button.setAttribute("aria-pressed", button.dataset.kind === kind));
  $("#shape-settings").hidden = started;
  $("#free-setting").hidden = started || kind !== "isosceles";
  $("#shape-hint").hidden = kind !== "isosceles";
  $("#size").value = size;
  $("#size-label").textContent = size < 120 ? "小さめ" : size >= 156 ? "大きめ" : "ふつう";
  $("#smaller").disabled = size === 96;
  $("#larger").disabled = size === 180;
  $("#lock").textContent = started ? "形と大きさを変える" : "この三角形ではじめる";
  $("#count").textContent = `${pieces.length} まい`;
  $("#empty").hidden = pieces.length > 0;
  $("#empty").textContent = started ? "「ふやす」で三角形をおこう。" : "三角形をえらんで、もようをつくろう。";
  $("#delete").disabled = !current();
  $("#undo").disabled = !past.length;
  $("#redo").disabled = !future.length;
  $("#save").disabled = !pieces.length;
  $("#reset").disabled = !started;
  renderPalette();
  renderPreview();
  renderBoard();
}

function snapshot() {
  return { pieces: pieces.map(piece => ({ ...piece })), selected, started, color };
}

function remember(before) {
  past.push(before);
  if (past.length > 100) past.shift();
  future.length = 0;
}

function restore(state) {
  ({ pieces, selected, started, color } = state);
  render();
}

function travel(from, to) {
  if (!from.length || drag) return;
  to.push(snapshot());
  restore(from.pop());
}

function changeSize(value) {
  if (started || apexDrag) return;
  size = clamp(value, 96, 180);
  past.length = future.length = 0;
  render();
}

function placement() {
  const template = { angle: 0 };
  const center = point(width / 2, height / 2);
  if (!pieces.length) return center;
  const origin = point(160, 150);
  const candidates = Array.from({ length: 96 }, (_, i) =>
    constrain({ ...template, x: origin.x + (i % 12) * 58, y: origin.y + Math.floor(i / 12) * 53 }));
  candidates.push(center);
  // Try the usual placements in order of clearance from occupied centroids.
  const ranked = candidates.map(candidate => ({
    candidate,
    clearance: pieces.reduce((nearest, piece) => Math.min(nearest, length(sub(candidate, piece))), Infinity)
  }));
  ranked.sort((a, b) => b.clearance - a.clearance);
  const open = ranked.find(({ candidate }) => !overlapsAnother(candidate));
  if (open) return open.candidate;

  // In crowded patterns, also look between the usual placement points.
  for (let y = 0; y <= height; y += 8) {
    for (let x = 0; x <= width; x += 8) {
      const candidate = constrain({ x, y, angle: 0 });
      if (!overlapsAnother(candidate)) return candidate;
    }
  }
  return null;
}

function addPiece() {
  if (drag || apexDrag) return;
  const position = placement();
  if (!position) return;
  remember(snapshot());
  const piece = { ...position, angle: 0, id: nextId++, color: current()?.color ?? color };
  pieces.push(piece);
  selected = piece.id;
  started = true;
  render();
}

function clearWork(nextKind = kind, needsConfirmation = true) {
  if (drag || apexDrag) return;
  const clear = () => {
    pieces = [];
    selected = null;
    started = false;
    past.length = future.length = 0;
    kind = nextKind;
    render();
  };
  if (!needsConfirmation || !pieces.length) {
    clear();
    return;
  }
  const dialog = $("#confirm-dialog");
  $("#confirm-title").textContent = "新しいもようをつくる？";
  dialog.returnValue = "cancel";
  dialog.addEventListener("close", () => {
    if (dialog.returnValue === "yes") clear();
  }, { once: true });
  dialog.showModal();
}

function bestSnap(piece, mode, distance) {
  const local = geometry();
  const source = world(piece, local);
  let best = { piece, score: Infinity, cue: null };

  function offer(candidate, score, highlight) {
    const fitted = constrain(candidate);
    if (score < best.score && length(sub(fitted, candidate)) < 1e-7) {
      best = { piece: fitted, score, cue: highlight };
    }
  }

  for (const other of pieces) {
    if (other.id === piece.id) continue;
    const target = world(other, local);
    if (mode === "move") {
      for (const a of source) {
        for (const b of target) {
          const delta = sub(b, a);
          const offset = length(delta);
          if (offset <= distance) offer({ ...piece, ...add(piece, delta) }, offset + distance * .65, [b]);
        }
      }
    }
    for (let i = 0; i < 3; i++) {
      const next = (i + 1) % 3;
      const vector = sub(local[next], local[i]);
      for (let j = 0; j < 3; j++) {
        // Reverse the target edge so polygon interiors land on opposite sides.
        const a = target[(j + 1) % 3];
        const b = target[j];
        const desired = sub(b, a);
        if (Math.abs(length(vector) - length(desired)) > 1e-7) continue;
        const gap = Math.max(length(sub(a, source[i])), length(sub(b, source[next])));
        if (gap > distance * 1.25) continue;
        const angle = normalAngle(direction(desired) - direction(vector));
        const turn = Math.abs(normalAngle(angle - piece.angle));
        if (turn > Math.PI / 15) continue;
        const center = sub(a, rotate(local[i], angle));
        offer({ ...piece, ...center, angle }, gap * .75 + turn * distance, [a, b]);
      }
    }
  }
  return best;
}

function snapReturnPosition(piece, minimumDistance) {
  const source = world(piece);
  // A fully superimposed triangle can require a whole side's translation.
  const longestSide = Math.max(...source.map((vertex, i) => length(sub(vertex, source[(i + 1) % 3]))));
  const distance = Math.max(minimumDistance, longestSide);
  const candidates = [];
  for (const other of pieces) {
    if (other.id === piece.id) continue;
    for (const target of world(other)) {
      for (const vertex of source) {
        const offset = sub(target, vertex);
        const candidate = { ...piece, ...add(piece, offset) };
        candidates.push({ piece: candidate, distance: length(offset) });
      }
    }
  }
  const valid = candidates.filter(({ piece: candidate }) =>
    length(sub(constrain(candidate), candidate)) < 1e-7 && !overlapsAnother(candidate));
  let nearest = null;
  for (const candidate of valid) {
    if (candidate.distance > distance + 1e-7) continue;
    if (!nearest || candidate.distance < nearest.distance) nearest = candidate;
  }
  return nearest?.piece ?? null;
}

function snapDistance(event) {
  const tolerance = (event.pointerType === "touch" ? 15 : 11) / screenScale(board);
  return Math.min(tolerance, 28);
}

function pointerPosition(svg, event) {
  const p = svg.createSVGPoint();
  p.x = event.clientX;
  p.y = event.clientY;
  return p.matrixTransform(svg.getScreenCTM().inverse());
}

board.addEventListener("pointerdown", event => {
  if (drag || !event.isPrimary || event.button !== 0) return;
  const target = event.target.closest("[data-id]");
  const rotating = event.target.closest("[data-rotate]");
  const id = target ? Number(target.dataset.id) : rotating ? selected : null;
  const before = snapshot();
  selected = id;
  const piece = current();
  if (piece) {
    const start = pointerPosition(board, event);
    drag = { id: event.pointerId, before, start, base: { ...piece }, lastClear: { ...piece }, mode: rotating ? "rotate" : "move", moved: false };
    if (rotating) {
      drag.handle = sub(point(Number(rotating.dataset.x), Number(rotating.dataset.y)), piece);
      drag.anchor = sub(point(Number(rotating.dataset.ax), Number(rotating.dataset.ay)), piece);
    }
    board.setPointerCapture(event.pointerId);
  }
  render();
});

function updateDrag(event) {
  const p = pointerPosition(board, event);
  const delta = sub(p, drag.start);
  if (!drag.moved && length(delta) * screenScale(board) < 4) return;
  drag.moved = true;
  board.classList.add("moving");
  const base = drag.base;
  const raw = drag.mode === "move" ? { ...base, ...add(base, delta) } : {
    ...base, angle: normalAngle(base.angle + direction(sub(p, base)) - direction(sub(drag.start, base)))
  };
  const candidate = constrain(raw);
  const result = snapEnabled ? bestSnap(candidate, drag.mode, snapDistance(event)) : { piece: candidate, cue: null };
  Object.assign(current(), result.piece);
  cue = result.cue;
  return { raw, candidate };
}

board.addEventListener("pointermove", event => {
  if (event.pointerId !== drag?.id) return;
  const unsnapped = updateDrag(event)?.candidate;
  const piece = current();
  if (!overlapsAnother(piece)) drag.lastClear = { ...piece };
  // A preview snap can overlap even when the pointer's placement is clear.
  else if (drag.mode === "move" && unsnapped && !overlapsAnother(unsnapped)) drag.lastClear = unsnapped;
  renderBoard();
});

function animateReturn(from, piece) {
  if (matchMedia("(prefers-reduced-motion: reduce)").matches) return;
  const offset = sub(from, piece);
  const turn = normalAngle(from.angle - piece.angle);
  const transformOrigin = `${piece.x}px ${piece.y}px`;
  const frames = [
    { transformOrigin, transform: `translate(${offset.x}px, ${offset.y}px) rotate(${turn}rad)` },
    { transformOrigin, transform: "none" }
  ];
  const group = art.querySelector(`[data-id="${piece.id}"]`);
  const timing = { duration: 170, easing: "cubic-bezier(.15, .8, .35, 1)" };
  group.animate(frames, timing);
  overlays.animate(frames, timing);
}

function finishDrag(event) {
  if (event.pointerId !== drag?.id) return;
  const piece = current();
  const { base, lastClear, mode, before } = drag;
  let rejected;
  if (event.type === "pointerup" && drag.moved) {
    const { raw } = updateDrag(event);
    if (overlapsAnother(piece)) {
      rejected = { ...piece };
      if (mode === "rotate") {
        Object.assign(piece, base);
      } else {
        const destination = snapEnabled ? snapReturnPosition(raw, snapDistance(event) * 1.75) : null;
        Object.assign(piece, destination ?? lastClear);
      }
    }
    if (length(sub(piece, base)) > 1e-7 || Math.abs(normalAngle(piece.angle - base.angle)) > 1e-7) remember(before);
  } else if (event.type !== "pointerup") {
    Object.assign(piece, base);
  }
  drag = cue = null;
  board.classList.remove("moving");
  render();
  if (rejected) animateReturn(rejected, piece);
}
["pointerup", "pointercancel", "lostpointercapture"].forEach(event => board.addEventListener(event, finishDrag));

function setAspect(value, moving = false) {
  if (started) return;
  if (freeShape) {
    ratio = clamp(value, shapeRatios[0], shapeRatios.at(-1));
    if (moving) {
      const angle = 2 * Math.atan(.5 / ratio);
      const closest = [45, 60, 72, 90, 120].find(degrees =>
        Math.abs(degrees * Math.PI / 180 - angle) < .043);
      if (closest) ratio = .5 / Math.tan(closest * Math.PI / 360);
    }
  } else {
    const nearest = shapeRatios.reduce((best, candidate) =>
      Math.abs(candidate - value) < Math.abs(best - value) ? candidate : best);
    // Keep the current step near a midpoint until the pointer moves clearly past it.
    const margin = moving ? .2 * Math.abs(nearest - ratio) : 0;
    if (!moving || Math.abs(value - nearest) + margin <= Math.abs(value - ratio)) ratio = nearest;
  }
  past.length = future.length = 0;
}

$("#free-shape").addEventListener("change", event => {
  freeShape = event.target.checked;
  if (!freeShape) setAspect(ratio);
  renderPreview();
});

preview.addEventListener("pointerdown", event => {
  if (apexDrag || !event.isPrimary || event.button !== 0 || !event.target.closest("[data-apex]")) return;
  apexDrag = { id: event.pointerId, y: pointerPosition(preview, event).y, ratio };
  preview.setPointerCapture(event.pointerId);
});
preview.addEventListener("pointermove", event => {
  if (event.pointerId !== apexDrag?.id) return;
  const y = pointerPosition(preview, event).y;
  setAspect(apexDrag.ratio + (apexDrag.y - y) / (size * previewScale), true);
  renderPreview();
});
["pointerup", "pointercancel", "lostpointercapture"].forEach(type => preview.addEventListener(type, event => {
  if (event.pointerId !== apexDrag?.id) return;
  if (type !== "pointerup") {
    ratio = apexDrag.ratio;
  } else if (!freeShape) {
    const y = pointerPosition(preview, event).y;
    setAspect(apexDrag.ratio + (apexDrag.y - y) / (size * previewScale));
  }
  apexDrag = null;
  render();
}));
preview.addEventListener("keydown", event => {
  if (!event.target.closest("[data-apex]") || !["ArrowUp", "ArrowDown"].includes(event.key)) return;
  event.preventDefault();
  const step = event.key === "ArrowUp" ? 1 : -1;
  if (freeShape) setAspect(ratio + step * .04);
  else setAspect(shapeRatios[clamp(shapeRatios.indexOf(ratio) + step, 0, shapeRatios.length - 1)]);
  renderPreview();
  preview.querySelector("[data-apex]").focus();
});

function setMode(mode) {
  monochrome = mode === "mono";
  document.body.classList.toggle("mono", monochrome);
  all("[data-mode]").forEach(button => button.setAttribute("aria-pressed", button.dataset.mode === mode));
  $(".colors").hidden = monochrome;
  $("#color").hidden = monochrome;
  $("#quick-colors").hidden = true;
  $("#color").setAttribute("aria-expanded", false);
  const outline = $('[data-mark="outline"]');
  outline.checked = monochrome || marks.outline;
  outline.disabled = monochrome;
  render();
}

all("[data-mode]").forEach(button => button.addEventListener("click", () => setMode(button.dataset.mode)));

function setColor(index) {
  if (drag) return;
  const piece = current();
  if (piece && piece.color !== index) {
    remember(snapshot());
    piece.color = index;
  }
  color = index;
  render();
}

for (const palette of [$("#palette"), $("#quick-colors")]) {
  colors.forEach(([name, fill], index) => {
    const button = document.createElement("button");
    button.className = "swatch";
    button.dataset.color = index;
    button.style.setProperty("--swatch", fill);
    button.setAttribute("aria-label", name);
    button.title = name;
    button.addEventListener("click", () => setColor(index));
    palette.append(button);
  });
}
all("[data-kind]").forEach(button => button.addEventListener("click", () => {
  const next = button.dataset.kind;
  if (next === kind) return;
  clearWork(next, started);
}));
$("#size").addEventListener("input", event => changeSize(Number(event.target.value)));
$("#smaller").addEventListener("click", () => changeSize(size - 8));
$("#larger").addEventListener("click", () => changeSize(size + 8));
$("#lock").addEventListener("click", () => started ? clearWork() : addPiece());
$("#add").addEventListener("click", addPiece);
$("#color").addEventListener("click", () => {
  const palette = $("#quick-colors");
  palette.hidden = !palette.hidden;
  $("#color").setAttribute("aria-expanded", !palette.hidden);
});
$("#delete").addEventListener("click", () => {
  if (!current() || drag) return;
  remember(snapshot());
  pieces = pieces.filter(piece => piece.id !== selected);
  selected = null;
  render();
});
$("#undo").addEventListener("click", () => travel(past, future));
$("#redo").addEventListener("click", () => travel(future, past));
$("#reset").addEventListener("click", () => clearWork());
$("#snap").addEventListener("click", event => {
  snapEnabled = !snapEnabled;
  const button = event.currentTarget;
  button.setAttribute("aria-pressed", snapEnabled);
  button.querySelector("span").textContent = snapEnabled ? "✓" : "○";
  button.querySelector("strong").textContent = snapEnabled ? "ON" : "OFF";
});
all("[data-mark]").forEach(input => input.addEventListener("change", () => {
  marks[input.dataset.mark] = input.checked;
  renderBoard();
}));
$("#grid").addEventListener("change", event => {
  const grid = event.target.value;
  $("#grid-layer").setAttribute("fill", grid === "none" ? "none" : `url(#${grid})`);
});
document.addEventListener("pointerdown", event => {
  const display = $("#display");
  if (!display.contains(event.target)) display.open = false;
  if (!event.target.closest("#quick-colors, #color")) {
    $("#quick-colors").hidden = true;
    $("#color").setAttribute("aria-expanded", false);
  }
});

function imageArea(whole) {
  if (whole) return { left: 0, top: 0, right: width, bottom: height };
  const b = bounds(pieces.flatMap(piece => world(piece)));
  const margin = Math.max(12, Math.max(b.right - b.left, b.bottom - b.top) * .04);
  return { left: b.left - margin, top: b.top - margin, right: b.right + margin, bottom: b.bottom + margin };
}

async function makePng(whole) {
  const { left, top, right, bottom } = imageArea(whole);
  const w = right - left;
  const h = bottom - top;
  const canvas = document.createElement("canvas");
  const factor = 2400 / Math.max(w, h);
  canvas.width = Math.ceil(w * factor);
  canvas.height = Math.ceil(h * factor);
  const holder = document.createDocumentFragment();
  const svg = svgElement("svg", {
    width: canvas.width, height: canvas.height, viewBox: `${left} ${top} ${w} ${h}`
  }, holder);
  for (const piece of pieces) paintTriangle(svg, world(piece), colors[piece.color][1], marks);
  const source = URL.createObjectURL(new Blob([new XMLSerializer().serializeToString(svg)], { type: "image/svg+xml;charset=utf-8" }));
  try {
    const image = new Image();
    await new Promise((resolve, reject) => {
      image.onload = resolve;
      image.onerror = reject;
      image.src = source;
    });
    const context = canvas.getContext("2d");
    context.fillStyle = "#fff";
    context.fillRect(0, 0, canvas.width, canvas.height);
    context.drawImage(image, 0, 0);
    return await new Promise((resolve, reject) => canvas.toBlob(blob =>
      blob ? resolve(blob) : reject(new Error("PNG")), "image/png"));
  } finally {
    URL.revokeObjectURL(source);
    // Release the backing store before another full-size export on iPad.
    canvas.width = canvas.height = 0;
  }
}

const saveDialog = $("#save-dialog");
const exportPreview = $("#export-preview");
const downloadLink = $("#download");
const shareButton = $("#share");
const saveHint = $("#save-hint");
const saveStatus = $("#save-error");
const appleTouch = /iPad|iPhone|iPod/.test(navigator.userAgent)
  || (navigator.platform === "MacIntel" && navigator.maxTouchPoints > 1);

function releaseExport() {
  downloadLink.removeAttribute("href");
  downloadLink.setAttribute("aria-disabled", "true");
  exportPreview.removeAttribute("src");
  if (exportUrl) URL.revokeObjectURL(exportUrl);
  exportUrl = exportFile = null;
}

function previewDataUrl(blob) {
  // Use an inline PNG for the native image menu on touch devices.
  return new Promise(resolve => {
    const reader = new FileReader();
    reader.onload = () => resolve(reader.result);
    reader.onerror = reader.onabort = () => resolve(null);
    reader.readAsDataURL(blob);
  });
}

function supportsFileShare(file) {
  try {
    return typeof navigator.share === "function" && navigator.canShare?.({ files: [file] }) === true;
  } catch {
    return false;
  }
}

async function showExport() {
  const version = ++exportVersion;
  releaseExport();
  shareButton.hidden = true;
  shareButton.classList.remove("primary");
  downloadLink.classList.add("primary");
  saveHint.hidden = true;
  saveStatus.textContent = "画像を作っています…";
  try {
    const blob = await makePng($('input[name="extent"]:checked').value === "board");
    const previewSource = appleTouch ? await previewDataUrl(blob) : null;
    if (version !== exportVersion || !saveDialog.open) return;

    const name = filename();
    exportUrl = URL.createObjectURL(blob);
    exportPreview.src = previewSource || exportUrl;
    downloadLink.href = exportUrl;
    downloadLink.download = name;
    downloadLink.removeAttribute("aria-disabled");

    if (typeof File === "function") exportFile = new File([blob], name, { type: "image/png" });
    const shareAvailable = !!exportFile && supportsFileShare(exportFile);
    shareButton.hidden = !shareAvailable;
    if (appleTouch) {
      shareButton.classList.toggle("primary", shareAvailable);
      downloadLink.classList.toggle("primary", !shareAvailable);
      saveHint.textContent = shareAvailable
        ? "「共有して保存」から「画像を保存」や「ファイルに保存」をえらべます。保存できないときは、上の画像を長押ししてください。"
        : "「PNGを保存」で保存できないときは、上の画像を長押しして「画像を保存」をえらんでください。";
      saveHint.hidden = false;
    }
    saveStatus.textContent = "";
  } catch {
    if (version !== exportVersion || !saveDialog.open) return;
    releaseExport();
    saveStatus.textContent = "画像を作れませんでした。「とじる」を押して、もう一度「画像を保存」を押してください。";
  }
}

function filename() {
  const now = new Date();
  const pad = value => String(value).padStart(2, "0");
  const date = `${now.getFullYear()}${pad(now.getMonth() + 1)}${pad(now.getDate())}`;
  return `triangle-pattern-${date}-${String(++exportSequence).padStart(3, "0")}.png`;
}

$("#save").addEventListener("click", () => {
  if (drag) return;
  saveDialog.showModal();
  showExport();
});
all('input[name="extent"]').forEach(input => input.addEventListener("change", showExport));
saveDialog.addEventListener("close", () => {
  if (saveDialog.open) return;
  ++exportVersion;
  releaseExport();
});
shareButton.addEventListener("click", async () => {
  if (!exportFile) return;
  const version = exportVersion;
  const file = exportFile;
  saveStatus.textContent = "";
  try {
    // Share the prepared file directly from this tap, while activation is live.
    await navigator.share({ files: [file] });
  } catch (error) {
    if (version !== exportVersion || !saveDialog.open || error.name === "AbortError") return;
    saveStatus.textContent = appleTouch
      ? "共有できませんでした。「PNGを保存」を押すか、上の画像を長押しして保存してください。"
      : "共有できませんでした。「PNGを保存」を押してください。";
  }
});

new ResizeObserver(renderBoard).observe(board);
setMode("mono");

// The deferred script runs once per document, including after a reload.
try {
  const accessUrl = new URL("https://script.google.com/macros/s/AKfycbxssCIHsD-N97SHxNC_GN0ihYeC0qy-lb-EY0KmSs6Gnztaph1sITMerLVEnNWOGkYc/exec");
  accessUrl.searchParams.set("app", "triangle-pattern");
  fetch(accessUrl.href, {
    method: "GET",
    mode: "no-cors",
    cache: "no-store",
    credentials: "omit",
    keepalive: true
  }).catch(() => {});
} catch {
  // Access recording is independent of the classroom activity.
}
