"""Which modules to change first. cuts.py <out dir> <root theorem names or 'all'> <steps>
Model: next(m) = modules m really needs + its present imports, unless m is cut.
 'imports of m cut' : m keeps all its declarations and imports only what they use.
 'm stripped'       : m keeps only the declarations that the theorems use."""
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent)); sys.dont_write_bytecode = True
from load import *
d = load(sys.argv[1]); R = list(ROOTS) if sys.argv[2] == 'all' else sys.argv[2].split(','); K = int(sys.argv[3])
A = reach([d.id[x] for t in R for x in ROOTS[t]], lambda i: d.use[i])
start = ['LogicUnity.CrossRepo.'+MODROOT[t] for t in R]
need = {m: {d.modof(m, j) for i in d.own[m] for j in d.use[i]} - {m} for m in d.mods}
keep = {m: set() for m in d.mods}
for i in A: keep[d.mod[i]] |= {d.modof(d.mod[i], j) for j in d.use[i]} - {d.mod[i]}
cur = {m: need[m] | {x for x in d.imp[m] if x in d.repo} for m in d.mods}
def size(g): return reach(start, lambda m: g[m])
def L(s): return sum(d.lines[m] for m in s)
def run(name, cur, alt, K):
    c = size(cur); print(f'{name}: start {len(c)} modules {L(c)} lines'); done = []
    for _ in range(K):
        best = None
        for m in c:
            if m in done or alt[m] >= cur[m]: continue
            o = cur[m]; cur[m] = alt[m]; s = size(cur); cur[m] = o
            if best is None or L(s) < best[0]: best = (L(s), m, s)
        if best is None or best[0] == L(c): print('  no single further change helps'); break
        cur[best[1]] = alt[best[1]]; done.append(best[1])
        print(f"  {best[1].replace('LogicUnity.CrossRepo.','')} ({d.lines[best[1]]} lines): -> {len(best[2])} modules {best[0]} lines")
        c = best[2]
    return done
allcut = {m: set(need[m]) for m in d.mods}
c = size(allcut); print('all imports cut:', len(c), L(c)); c = size(keep); print('all stripped:', len(c), L(c))
run('imports only', dict(cur), need, K)
run('strip after all imports are cut', dict(allcut), keep, K)
run('strip and cut one module at a time', dict(cur), keep, K)
