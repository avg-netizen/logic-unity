"""For given modules: imports that nothing in the module uses, what should stand there instead, and the closure if only that module is changed. edges.py <out dir> <short names…>"""
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent)); sys.dont_write_bytecode = True
from load import *
d = load(sys.argv[1]); P = 'LogicUnity.CrossRepo.'; sh = lambda m: m.replace(P, '')
own = lambda m: [x for x in d.imp[m] if x in d.repo]
need = {m: {d.modof(m, j) for i in d.own[m] for j in d.use[i]} - {m} for m in d.mods}
g = {m: need[m] | set(own(m)) for m in d.mods}; clo = {}
def cl(m):
    if m not in clo: clo[m] = reach([m], own)
    return clo[m]
used = set(open(sys.argv[1]+'/used.txt').read().split())
start = [P+x for x in MODROOT.values()]; full = len(reach(start, lambda m: g[m]))
par = {}
for s in sys.argv[2:]:
    m = P+s if P+s in d.repo else s
    red = [x for x in own(m) if not (need[m] & cl(x)) ]
    # needed modules not below another needed one
    mn = [x for x in need[m] if not any(x != y and x in cl(y) for y in need[m])]
    o = g[m]; g[m] = need[m]; c = len(reach(start, lambda x: g[x])); g[m] = o
    print(f"{sh(m)} [{'used' if m in used else 'not used'}]: closure {len(cl(m))}; imports {[(sh(x), len(cl(x))) for x in own(m)]}; nothing used from below {[sh(x) for x in red]}; would do {[(sh(x), len(cl(x))) for x in mn]} -> all together {full} -> {c}; imported by {sum(m in own(x) for x in d.mods)}: {[sh(x) for x in d.mods if m in own(x)][:4]}")
