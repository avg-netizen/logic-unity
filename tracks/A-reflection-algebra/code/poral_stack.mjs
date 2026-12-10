// A-R41.  Stacked gadgets on the reflection side (PORAL, READ-ONLY oracle).
// Nodes 0 < a < b1 < c1 = b1 + a < b2 < c2 = b2 + a < ... ; arcs b_i <=_1 c_i and
// a <=_1 (top), where top is c_n or a further node.  Variants: the gadgets nested (b_{i+1}
// <=_1 c_{i+1} only) or chained (b_i <=_1 c_n).  Reports the tool's ordinal of a.
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
const here = path.dirname(fileURLToPath(import.meta.url));
const WEB = path.resolve(here, '../../../../inverse/samuel-allen-alexander/poralUI/web');
const url = f => pathToFileURL(path.join(WEB, f)).href;
const { Engine, decodePattern } = await import(url('engine.js'));
const { realizePattern, verify, format } = await import(url('theta.js'));
const E = await Engine.create();
function run(name, body) {
  try {
    const norm = E.simplify(E.normalize(body));
    const r = realizePattern(decodePattern(norm));
    const ok = verify(r).length === 0;
    return { name, input: body, pattern: norm, nodes: decodePattern(norm).nodes.length, verified: ok,
             value: ok ? format(r.vals[r.inserted ? 2 : 1]) : null };
  } catch (e) { return { name, input: body, error: String(e).slice(0, 100) }; }
}
// node indices: 0 = 0, 1 = a, then pairs (b_i, c_i): b_i = 2i, c_i = 2i+1 (i = 1..n)
function stacked(n, nested, extra) {
  const N = 2 * n + 2;               // nodes 0..2n+1
  const less1 = new Array(N).fill(0).map((_, i) => i);
  const dec = new Array(N).fill(null);
  for (let i = 1; i <= n; i++) {
    dec[2 * i + 1] = [2 * i, 1];      // c_i = b_i + a
    less1[2 * i] = nested ? 2 * i + 1 : 2 * n + 1;   // b_i <=_1 c_i, or b_i <=_1 c_n
  }
  let top = 2 * n + 1;
  const nodes = [];
  for (let i = 0; i < N; i++) nodes.push(i);
  let parts = nodes.map(i => (dec[i] ? `${less1[i]}=${dec[i].join('.')}` : `${less1[i]}`));
  if (extra === 'ind') { parts.push(`${N}`); top = N; }
  if (extra === 'plus_a') { parts.push(`${N}=${2 * n + 1}.1`); top = N; }
  // a reaches top
  parts[1] = `${top}`;
  for (let i = 2; i < parts.length; i++) {
    const p = parts[i].split('='); let l = Number(p[0]);
    if (l < i) l = i; parts[i] = p.length > 1 ? `${l}=${p[1]}` : `${l}`;
  }
  return 'P1;' + parts.join(';');
}
const rows = [];
for (let n = 1; n <= 4; n++) for (const nested of [true, false]) for (const extra of [null, 'plus_a', 'ind']) {
  rows.push({ n, nested, extra, ...run(`n=${n} ${nested ? 'nested' : 'chained'} ${extra || ''}`, stacked(n, nested, extra)) });
}
console.log(JSON.stringify({ what: 'stacked gadgets (PORAL, read-only)', rows }, null, 1));
