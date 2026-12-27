"""Cross-checks for version 3. Python 3.11+, Node 18+; no network, no file writes.

1. Runs the whole test suite of version 2 against the calculator inside this page.
2. Checks the resemblance experiment with r1calc: each copy is exact, lies above the given points, is the lowest one
   among all candidates in a finite list, and fits below α exactly when the comparison ends at or before the endpoint.
3. Compares the matrix steps with a separate Python program, and one-row steps with the forest steps of version 2.
4. Compares the Laver tables for N = 0..10 with the Python tables, and the marks with version 2's reading.
"""
from bisect import bisect_left, bisect_right
from itertools import combinations
import importlib.util, json, random, subprocess, sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


v2 = load("v2_verify", HERE.parent / "pattern-demo-v2-2026-12-27/verify.py")
r1, laver = v2.r1, v2.laver


def reference_expand():
    """Take only the two functions from the older script; it runs a search when imported."""
    import ast
    src = (HERE.parent / "agents-2026-12-23/additive-rows/scratch/check_rows.py").read_text()
    tree = ast.parse(src)
    tree.body = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in ("anc", "expand")]
    env = {}
    exec(compile(tree, "check_rows", "exec"), env)
    return env["expand"]


RUN = r"""
const E = makePatternEngine(), R = makeResemblanceEngine(E), p = JSON.parse(require('fs').readFileSync(0,'utf8'))
const out = {}
out.mirror = p.mirror.map(([X,Y]) => R.mirror(X,Y).copy)
out.breaker = p.alphas.map(a => { const b = R.breaker(a); return [b.X,b.Y,R.mirror(b.X,b.Y).copy] })
out.below = p.alphas.map(a => [R.below(a,1),R.below(a,3)])
out.expand = p.matrices.map(([M,t]) => R.expand(M,t))
let steps = 0
for (const [M] of p.matrices) if (M[0].length === 1 && M.length <= 16) for (const m of [1,2]) {
  const a = E.print(E.step(E.parse(R.toForest(M)),m)), b = R.toForest(R.expand(M,2**m-1))
  if (a !== b) throw Error('one-row step '+JSON.stringify(M)); steps++
}
out.steps = steps
out.laver = Array.from({length:11},(_,N) => { const L = R.laver(N); return Array.from({length:L.n},(_,a) => Array.from({length:L.n},(_,b) => L.at(a+1,b+1))) })
out.period = Array.from({length:11},(_,N) => R.period(N,1))
let marks = 0
for (let N=2;N<=8;N++) for (let x=1;x<=2**N;x++) { if (JSON.stringify(R.marks(N,x)) !== JSON.stringify(E.probe(N,x,N-1).h)) throw Error('marks'); marks++ }
out.marks = marks
console.log(JSON.stringify(out))
"""


def main():
    v2.HERE = HERE
    v2.main()
    page = (HERE / "index.html").read_text(encoding="utf-8")
    code = "".join(page.split(f'<script id="{i}">', 1)[1].split("</script>", 1)[0] for i in ("pattern-engine", "resemblance-engine"))
    rnd = random.Random(27)
    W = r1.power(r1.ONE)
    exps = [r1.nat(0), r1.nat(1), r1.nat(2), W, r1.add(W, r1.ONE)]
    pool = [r1.ZERO]
    for e in exps:                                   # all sums with coefficients up to 2
        pool = [r1.add(r1.power(e, c), a) if c else a for c in range(3) for a in pool]
    pool = sorted(set(pool), key=__import__("functools").cmp_to_key(r1.compare))
    key = __import__("functools").cmp_to_key(r1.compare)
    keys = [key(a) for a in pool]
    # last[i]: position of the greatest listed ordinal that pool[i] resembles
    last = [bisect_right(keys, key(r1.endpoint(a))) - 1 for a in pool]
    assert all(r1.resembles(pool[i], pool[j]) == (j <= last[i]) for i, j in rnd.sample([(i, j) for i in range(243) for j in range(i, 243)], 3000))
    alphas = pool[1:]
    cases = []
    for _ in range(6000):
        i = rnd.randrange(1, len(pool))
        near = [j for j in range(i, len(pool)) if rnd.random() < .5 or j <= last[i]][:9]
        Y = sorted(rnd.sample(near, min(len(near), rnd.randint(1, 5))))
        X = sorted(rnd.sample(range(i), min(i, rnd.randint(0, 3))))
        cases.append((i, X, Y))
    matrices = []
    while len(matrices) < 6000:
        rows, M = rnd.randint(1, 3), []
        for j in range(rnd.randint(1, 9)):
            top = [0] * rows if not j else [rnd.randint(0, M[-1][0] + 1)]
            while len(top) < rows:
                top.append(rnd.randint(0, top[-1]))
            M.append(top)
        matrices.append([M, rnd.randint(1, 3)])
    payload = {"mirror": [[[pool[x] for x in X], [pool[y] for y in Y]] for _, X, Y in cases], "alphas": alphas, "matrices": matrices}
    res = json.loads(subprocess.run(["node", "-e", code + RUN], input=json.dumps(payload), text=True, stdout=subprocess.PIPE, check=True).stdout)

    lt = lambda a, b: r1.compare(a, b) < 0
    fits = broken = lowest = 0
    for (i, X, Y), copy in zip(cases, res["mirror"], strict=True):
        a, xs, ys, cs = pool[i], [pool[x] for x in X], [pool[y] for y in Y], [v2.cnf(c) for c in copy]
        up, down = xs + ys, xs + cs
        for m, n in combinations(range(len(up)), 2):
            assert lt(down[m], down[n]), "order"
            assert r1.resembles(up[m], up[n]) == r1.resembles(down[m], down[n]), "relation"
        inside = lt(cs[-1], a)
        # α ≤₁ β for some β beyond all of Y exactly if Y stays below the endpoint
        if lt(ys[-1], r1.endpoint(a)):
            assert inside
        fits += inside
        broken += not inside
        if len(ys) <= 2:                             # lowest among all exact copies in the list
            at = [bisect_left(keys, key(c)) for c in cs]
            want = [up_n <= last[up_m] for up_m, up_n in combinations(X + Y, 2)]
            for t in combinations(range(X[-1] + 1 if X else 0, len(pool)), len(ys)):
                if all((n <= last[m]) == w for (m, n), w in zip(combinations(X + list(t), 2), want)):
                    assert all(c <= z for c, z in zip(at, t)), "not lowest"
                    lowest += 1
    for a, (X, Y, copy) in zip(alphas, res["breaker"], strict=True):
        Y, copy = [v2.cnf(y) for y in Y], [v2.cnf(c) for c in copy]
        assert Y[0] == a and Y[-1] == r1.endpoint(a) and not lt(copy[-1], a)
        assert all(lt(v2.cnf(x), a) for x in X)
    for a, (s, t) in zip(alphas, res["below"], strict=True):
        assert lt(v2.cnf(s), a) and lt(v2.cnf(t), a) and r1.compare(v2.cnf(s), v2.cnf(t)) <= 0
    expand = reference_expand()
    for (M, t), got in zip(matrices, res["expand"], strict=True):
        want = expand([tuple(c) for c in M], t)[0]
        assert [list(c) for c in want] == got, (M, t, want, got)
    for N, T in enumerate(res["laver"]):
        n = 2 ** N
        if N:
            ref = laver.table(N)
            assert all(T[a - 1] == list(ref[a][1:]) for a in range(1, n + 1))
    assert res["period"] == [1, 1, 2, 4, 4, 8, 8, 8, 8, 16, 16]
    print(f"Passed {len(cases):,} patterns ({fits:,} with a copy, {broken:,} without), {lowest:,} rival copies, {len(alphas)} breaking patterns, "
          f"{len(matrices):,} matrix steps, {res['steps']:,} one-row steps, Laver tables up to N = 10, {res['marks']} mark rows")


if __name__ == "__main__":
    main()
