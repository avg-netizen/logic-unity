// Targeted reflection patterns. The sibling oracle is imported read-only.
import {Engine, decodePattern} from '../../../../inverse/samuel-allen-alexander/poralUI/web/engine.js';
import {realizePattern, verify, format} from '../../../../inverse/samuel-allen-alexander/poralUI/web/theta.js';
import assert from 'node:assert/strict';

const engine = await Engine.create();
function evaluate(body) {
  const normalized = engine.simplify(engine.normalize(body));
  const realized = realizePattern(decodePattern(normalized));
  assert.deepEqual(verify(realized), []);
  return {body, normalized, value: format(realized.vals[realized.inserted ? 2 : 1])};
}

function* lists(prefix, largest, length) {
  if (prefix.length > 0) yield prefix;
  if (prefix.length === length) return;
  for (let e = largest; e >= 0; e--) yield* lists([...prefix, e], e, length);
}

function expected(exponents, x) {
  const out = [];
  for (let i = 0; i < exponents.length;) {
    const e = exponents[i];
    let n = 1;
    while (exponents[i+n] === e) n++;
    const arg = e === 0 ? 'Ω₁' : `Ω₁ + ${e}`;
    out.push(`ϑ₁(${arg})` + (n === 1 ? '' : `·${n}`));
    i += n;
  }
  if (x > 0) out.push('Ω₁' + (x === 1 ? '' : `·${x}`));
  return `ϑ(${out.join(' + ')})`;
}

// b has exponent zero. e>=1 numbers the subsequent indecomposables after c=b+a.
function pattern(es, j) {
  if (es.length === 1 && es[0] === 0 && j === 1) return 'P1;0;3;3;3=2.1';
  const lastInd = es[0] + 3;
  const single = es.length === 1 && j === 0;
  const top = lastInd + (single ? 0 : 1);
  const reaches = ['P1','0',String(top),'3','3=2.1'];
  for (let n = 4; n <= lastInd; n++) reaches.push(String(n));
  if (!single) {
    const parts = [...es.map(e => e === 0 ? 2 : e+3), ...Array(j).fill(1)];
    reaches.push(`${top}=${parts.join('.')}`);
  }
  return reaches.join(';');
}

const rows = [];
for (const es of lists([], 4, 4)) for (let j = 0; j <= 3; j++) {
  if (es.length === 1 && es[0] === 0 && j === 0) continue;
  const x = es.length === 1 && es[0] === 0 ? j-1 : j;
  const row = {...evaluate(pattern(es, j)), es, j, x};
  assert.equal(row.value, expected(es, x), JSON.stringify(row));
  rows.push(row);
}
const second = evaluate('P1;0;5;3;3=2.1;5;5=4.1');
assert.equal(second.value, 'ϑ(ϑ₁(Ω₁·2))');
const secondTails = [];
for (let q = 0; q <= 4; q++) for (let j = 0; j <= 4; j++) {
  if (q === 0 && j === 0) continue;
  const x = q === 0 ? j-1 : j;
  const parts = [4, ...Array(q).fill(2), ...Array(j).fill(1)];
  const row = q === 0 && j === 1 ? second :
    evaluate(`P1;0;6;3;3=2.1;5;5=4.1;6=${parts.join('.')}`);
  const terms = ['ϑ₁(Ω₁·2)'];
  if (q > 0) terms.push('ϑ₁(Ω₁)' + (q === 1 ? '' : `·${q}`));
  if (x > 0) terms.push('Ω₁' + (x === 1 ? '' : `·${x}`));
  assert.equal(row.value, `ϑ(${terms.join(' + ')})`, JSON.stringify(row));
  secondTails.push({...row, q, j, x});
}
assert.ok([...rows, ...secondTails].every(r => r.body === r.normalized));
console.log(JSON.stringify({bounds: {maximumExponent: 4, maximumHighSummands: 4, maximumTrailingA: 3,
    secondMaximumB: 4, secondMaximumA: 4},
  counts: {firstGadget: rows.length, mixedHighSummands: rows.filter(r => r.es[0] > 0 && r.es.includes(0)).length,
    mixedWithA: rows.filter(r => r.es[0] > 0 && r.j > 0).length, secondIncludingBare: secondTails.length},
  rows, second, secondTails}, null, 1));
