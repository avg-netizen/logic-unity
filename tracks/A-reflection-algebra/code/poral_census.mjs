// A-R35.  Full census of the ordinals notated by small additive patterns of resemblance,
// with one witness pattern of least size each, read off Alexander's PORAL (READ-ONLY
// oracle, as in poral_oracle.mjs).
//
//   node poral_census.mjs [max nodes, default 5] > ../results/poral_census.json
//
// An entry: the ordinal in the tool's display of Wilken's theta notation, the least
// number of nodes of a verified pattern in which some point has that value, that
// pattern (the tool's input syntax: per node, its <=_1-reach and its additive
// decomposition) and the index of the point.
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const WEB = path.resolve(here, '../../../../inverse/samuel-allen-alexander/poralUI/web');
const url = f => pathToFileURL(path.join(WEB, f)).href;
const { Engine, decodePattern } = await import(url('engine.js'));
const { realizePattern, verify, format, cmp, T1 } = await import(url('theta.js'));
const E = await Engine.create();
const N = Number(process.argv[2] || 5);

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
for (let n = 2; n <= N; n++) for (const l of less1s(n)) for (const d of decs(n)) {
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
    if (!cur || size < cur.size)
      best.set(txt, { size, val: r.vals[u], pattern: `P1;${body}`, point: u,
                      principal: r.vals[u].length === 1 });
  }
}
const census = [...best.entries()].sort((a, b) => cmp(T1, a[1].val, b[1].val))
  .map(([txt, v]) => ({ value: txt, nodes: v.size, principal: v.principal,
                        pattern: v.pattern, point: v.point }));
console.log(JSON.stringify({
  what: 'additive patterns of resemblance (PORAL, read-only): census of ordinals',
  'max nodes': N, tried, 'accepted and verified': valid, 'distinct ordinals': census.length,
  census }, null, 1));
