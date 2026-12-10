// A-R36.  The two-arc family above the Gamma_0 gadget, read off PORAL (READ-ONLY oracle):
// nodes 0 < a < b < c = b + a, arcs b <=_1 c and a <=_1 top, where top = c or a further
// node d = b*m + a*j (2 <= m + j <= 5).  Reports the tool's ordinal of a.
//
//   node poral_gadget.mjs > ../results/poral_gadget.json
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const WEB = path.resolve(here, '../../../../inverse/samuel-allen-alexander/poralUI/web');
const url = f => pathToFileURL(path.join(WEB, f)).href;
const { Engine, decodePattern } = await import(url('engine.js'));
const { realizePattern, verify, format } = await import(url('theta.js'));
const E = await Engine.create();

const rows = [];
function run(m, j, body) {
  let r, norm;
  try {
    norm = E.simplify(E.normalize(body));
    r = realizePattern(decodePattern(norm));
    if (verify(r).length) { rows.push({ m, j, input: body, verified: false }); return; }
  } catch (e) { rows.push({ m, j, input: body, error: String(e).slice(0, 80) }); return; }
  rows.push({ m, j, input: body, pattern: norm, nodes: decodePattern(norm).nodes.length,
              verified: true, value: format(r.vals[r.inserted ? 2 : 1]) });
}
run(1, 1, 'P1;0;3;3;3=2.1');
for (let m = 1; m <= 5; m++) for (let j = 0; m + j <= 5; j++) {
  if (m === 1 && j <= 1) continue;
  const dec = [...Array(m).fill(2), ...Array(j).fill(1)].join('.');
  run(m, j, `P1;0;4;3;3=2.1;4=${dec}`);
}
console.log(JSON.stringify({
  what: 'the gadget family: a <=_1 top, b <=_1 b + a, top = b*m + a*j (PORAL, read-only)', rows }, null, 1));
