// A-R36.  The single-arc fragment of additive patterns of resemblance, read off PORAL
// (READ-ONLY oracle): nodes 0 < a = n_1 < n_2 < ... < n_top, the only arc is a <=_1 n_top,
// every node above a is indecomposable or a sum of two to four earlier nodes.
//
//   node poral_single_arc.mjs [max nodes, default 6] > ../results/poral_single_arc.json
//
// For each pattern the tool accepts and verifies, the script computes the *shape* of the
// top node -- a = omega^0, the j-th further indecomposable = omega^j, sums add -- and
// compares the tool's ordinal of a with  theta(Omega * (-1 + shape)), written in the
// tool's display (Omega_1 * omega^e is theta_1(e) for e >= 1).
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const WEB = path.resolve(here, '../../../../inverse/samuel-allen-alexander/poralUI/web');
const url = f => pathToFileURL(path.join(WEB, f)).href;
const { Engine, decodePattern } = await import(url('engine.js'));
const { realizePattern, verify, format } = await import(url('theta.js'));
const E = await Engine.create();
const N = Number(process.argv[2] || 6);

function* decs(n) {            // decompositions of nodes 2 .. n-1
  const d = new Array(n).fill(null);
  const opts = i => {
    const o = [null];
    const rec = (pre, maxv) => {
      if (pre.length >= 2) o.push(pre.slice());
      if (pre.length === 4) return;
      for (let v = Math.min(maxv, i - 1); v >= 1; v--) rec([...pre, v], v);
    };
    rec([], i - 1);
    return o;
  };
  function* rec(i) {
    if (i === n) { yield d.slice(); return; }
    for (const o of opts(i)) { d[i] = o; yield* rec(i + 1); }
  }
  yield* rec(2);
}

function predicted(shape) {     // shape: exponents, non-increasing
  let xi = shape.slice();
  if (xi.every(e => e === 0)) xi = xi.slice(1);          // finite: -1 + k
  if (!xi.length) return null;
  const parts = [];
  for (let i = 0; i < xi.length;) {
    let j = i; while (j < xi.length && xi[j] === xi[i]) j++;
    const base = xi[i] === 0 ? 'Ω₁' : `ϑ₁(${xi[i] === 1 ? '1' : xi[i]})`;
    parts.push(j - i === 1 ? base : `${base}·${j - i}`);
    i = j;
  }
  return `ϑ(${parts.join(' + ')})`;
}

let tried = 0, accepted = 0, agree = 0;
const bad = [], shapes = new Map(), seen = new Set();
for (let n = 3; n <= N; n++) for (const d of decs(n)) {
  tried++;
  const l = [0, n - 1]; for (let i = 2; i < n; i++) l.push(i);
  const body = l.map((v, i) => (d[i] ? `${v}=${d[i].join('.')}` : `${v}`)).join(';');
  let r, norm;
  try {
    norm = E.simplify(E.normalize(`P1;${body}`));
    if (seen.has(norm)) continue;
    r = realizePattern(decodePattern(norm));
    if (verify(r).length) continue;
  } catch (e) { continue; }
  seen.add(norm);
  // the pattern the tool works with (after its simplification), without an inserted node
  const P = decodePattern(norm).nodes, m = P.length;
  const single = m >= 3 && P[1].less1 === m - 1 && P.slice(2).every((x, i) => x.less1 === i + 2);
  if (!single) continue;
  accepted++;
  const sh = [null, [0]]; let nextE = 1, ok = true;
  for (let i = 2; i < m; i++) {
    if (!P[i].dec) sh.push([nextE++]);
    else {
      const t = P[i].dec.flatMap(c => sh[c]);
      for (let k = 1; k < t.length; k++) if (t[k] > t[k - 1]) ok = false;
      sh.push(t);
    }
  }
  const value = format(r.vals[r.inserted ? 2 : 1]);
  const pred = ok ? predicted(sh[m - 1]) : null;
  if (pred === value) {
    agree++;
    const key = sh[m - 1].join(',');
    if (!shapes.has(key) || m < shapes.get(key).nodes) shapes.set(key, { nodes: m, pattern: norm, value });
  } else bad.push({ pattern: norm, shape: sh[m - 1], normal: ok, predicted: pred, value });
}
console.log(JSON.stringify({
  what: 'single-arc additive patterns (PORAL, read-only): ordinal of a against theta(Omega*(-1+shape of the top))',
  'max nodes': N, 'inputs tried': tried, 'distinct verified single-arc patterns (after the tool\'s simplification)': accepted,
  'equal to the prediction': agree, 'different': bad.length, 'first differences': bad.slice(0, 12),
  'shapes realized (exponents of the top; least pattern)': [...shapes.entries()].map(([k, v]) => ({ shape: k, ...v })),
}, null, 1));
