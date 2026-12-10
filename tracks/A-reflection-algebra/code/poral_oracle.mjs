// A-R20.  Reflection side above epsilon_0, read off Alexander's PORAL (additive patterns of
// resemblance, R_1^+) through its JavaScript interface -- used READ-ONLY as an oracle.
//
//   node poral_oracle.mjs [path to poralUI/web] > ../results/poral_patterns.json
//
// Default path: the sibling project in this vault
// (projects/inverse/samuel-allen-alexander/poralUI/web).  Nothing is written there.
// For each pattern the script reports the number of nodes after the engine's
// simplification, the ordinal of the designated point in Wilken's theta notation as the
// tool displays it, and whether the tool's own verification (order, sums, <=_1 via the
// reach function) passes.  It also lists every ordinal notated by a pattern with at most
// five nodes, with the least number of nodes.
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const WEB = process.argv[2] ||
  path.resolve(here, '../../../../inverse/samuel-allen-alexander/poralUI/web');
const url = f => pathToFileURL(path.join(WEB, f)).href;
const { Engine, decodePattern } = await import(url('engine.js'));
const { realizePattern, verify, format, cmp, T1 } = await import(url('theta.js'));
const E = await Engine.create();

function val(raw) {
  const norm = E.simplify(E.normalize(raw));
  const r = realizePattern(decodePattern(norm));
  return { pattern: raw, nodes: decodePattern(norm).nodes.length,
           value: format(r.vals[r.point]), verified: verify(r).length === 0 };
}

const named = [];
for (let k = 2; k <= 7; k++) {
  const parts = ['0', String(k)];
  for (let j = 2; j <= k; j++) parts.push(`${j}=${Array(j).fill(1).join('.')}`);
  named.push({ name: `a <1 a*${k}`, ...val('P1;' + parts.join(';')) });
}
named.push({ name: 'a <1 b', ...val('P1;0;2;2') });
named.push({ name: 'a <1 c, b <1 c, c = b + a', ...val('P1;0;3;3;3=2.1') });
// A-R25: the neighbours of 'a <1 b' (b, c, d additively indecomposable)
named.push({ name: 'a <1 b + a', ...val('P1;0;3;2;3=2.1') });
named.push({ name: 'a <1 b + a + a', ...val('P1;0;4;2;3=2.1;4=2.1.1') });
named.push({ name: 'a <1 b*2', ...val('P1;0;3;2;3=2.2') });
named.push({ name: 'a <1 c (b < c)', ...val('P1;0;3;2;3') });
named.push({ name: 'a <1 d (b < c < d)', ...val('P1;0;4;2;3;4') });

// all patterns with at most five nodes
function* less1s(n) {
  const l = new Array(n).fill(0);
  function* rec(i) {
    if (i === n) { yield l.slice(); return; }
    let hi = n - 1;
    for (let j = 1; j < i; j++) if (l[j] >= i) hi = Math.min(hi, l[j]);
    for (let v = i; v <= hi; v++) { l[i] = v; yield* rec(i + 1); }
  }
  yield* rec(1);
}
function* decs(n) {
  const d = new Array(n).fill(null);
  const opts = i => {
    const o = [null];
    for (let a = 1; a < i; a++) for (let b = 1; b <= a; b++) {
      o.push([a, b]);
      for (let c = 1; c <= b; c++) o.push([a, b, c]);
    }
    return o;
  };
  function* rec(i) {
    if (i === n) { yield d.slice(); return; }
    for (const o of opts(i)) { d[i] = o; yield* rec(i + 1); }
  }
  yield* rec(1);
}
const best = new Map();
let tried = 0, valid = 0;
for (let n = 2; n <= 5; n++) for (const l of less1s(n)) for (const d of decs(n)) {
  tried++;
  const body = l.map((v, i) => (d[i] ? `${v}=${d[i].join('.')}` : `${v}`)).join(';');
  let r;
  try {
    r = realizePattern(decodePattern(E.simplify(E.normalize(`P1;${body}`))));
    if (verify(r).length) continue;
  } catch (e) { continue; }
  valid++;
  const size = r.inserted ? r.nodes.length - 1 : r.nodes.length;
  for (let u = 1; u < r.vals.length; u++) {
    const txt = format(r.vals[u]);
    const cur = best.get(txt);
    if (!cur || size < cur.size) best.set(txt, { size, val: r.vals[u] });
  }
}
const census = [...best.entries()].sort((a, b) => cmp(T1, a[1].val, b[1].val))
  .map(([txt, v]) => ({ nodes: v.size, value: txt }));

console.log(JSON.stringify({
  what: 'additive patterns of resemblance (PORAL, read-only): ordinals of small patterns',
  named,
  census: { 'patterns tried (<= 5 nodes)': tried, 'accepted and verified': valid,
            'distinct ordinals': census.length, 'first 12 in order': census.slice(0, 12) },
}, null, 1));
