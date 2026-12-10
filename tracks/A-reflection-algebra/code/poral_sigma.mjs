// A-R45.  Two nested gadgets with tops b2*k and b2*k + a (PORAL, READ-ONLY oracle).
// nodes: 0, a=1, b1=2, c1=3 (=b1+a), b2=4, c2=5 (=b2+a), then top
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
const here = path.dirname(fileURLToPath(import.meta.url));
const WEB = path.resolve(here, '../../../../inverse/samuel-allen-alexander/poralUI/web');
const url = f => pathToFileURL(path.join(WEB, f)).href;
const { Engine, decodePattern } = await import(url('engine.js'));
const { realizePattern, verify, format } = await import(url('theta.js'));
const E = await Engine.create();
const rows = [];
function run(name, body) {
  try {
    const norm = E.simplify(E.normalize(body));
    const r = realizePattern(decodePattern(norm));
    rows.push({ name, input: body, pattern: norm, nodes: decodePattern(norm).nodes.length,
                verified: verify(r).length === 0, value: format(r.vals[r.inserted ? 2 : 1]) });
  } catch (e) { rows.push({ name, input: body, error: String(e).slice(0, 100) }); }
}
for (let k = 2; k <= 4; k++) {
  const dec = Array(k).fill(4).join('.');
  run(`b2*${k}`, `P1;0;6;3;3=2.1;5;5=4.1;6=${dec}`);
  run(`b2*${k}+a`, `P1;0;6;3;3=2.1;5;5=4.1;6=${dec}.1`);
}
run('b2 + b1', 'P1;0;6;3;3=2.1;5;5=4.1;6=4.2');
// three nested gadgets (b3 = 6, c3 = 7 = b3 + a), top b3*k and b3*k + a
for (let k = 1; k <= 3; k++) {
  const dec = Array(k).fill(6).join('.');
  if (k === 1) run('three gadgets, top c3', 'P1;0;7;3;3=2.1;5;5=4.1;7;7=6.1');
  else run(`three gadgets, top b3*${k}`, `P1;0;8;3;3=2.1;5;5=4.1;7;7=6.1;8=${dec}`);
  run(`three gadgets, top b3*${k}+a`, `P1;0;8;3;3=2.1;5;5=4.1;7;7=6.1;8=${dec}.1`);
}
console.log(JSON.stringify({ what: 'two nested gadgets, larger tops (PORAL, read-only)', rows }, null, 1));
