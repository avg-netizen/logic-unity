import sys, collections, re, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent)); sys.dont_write_bytecode = True
from load import *
d = load(sys.argv[1]); print('constants', len(d.mod), 'double names', d.dup)
def grp(m):
    if d.repo[m] != 'unity': return d.repo[m]
    s = m.split('.')[-1]
    for p in ('Road','Rn','Wilken','Dot','Gemini','Walls','Lineages'):
        if s.startswith(p): return p
    return 'other unity'
def show(t, ms, cs=None):
    c, l = collections.Counter(), collections.Counter()
    for m in ms: c[grp(m)] += 1; l[grp(m)] += d.lines[m]
    dl = ''
    if cs is not None:
        iv = collections.defaultdict(set)
        for i in cs:
            a, b = d.rng[i]
            if a: iv[d.mod[i]].update(range(a, b+1))
        dl = f' | constants {len(cs)}, lines of their declarations {sum(map(len, iv.values()))}'
    print(f'{t}: {len(ms)} modules, {sum(l.values())} lines{dl}\n   ' + ', '.join(f'{g} {c[g]}/{l[g]}' for g in sorted(c, key=lambda g: -l[g])))
MU = {m: {d.modof(m, j) for i in d.own[m] for j in d.use[i]} - {m} for m in d.mods}
U = {}
for t, r in ROOTS.items():
    cl = reach(['LogicUnity.CrossRepo.'+MODROOT[t]], lambda m: [x for x in d.imp[m] if x in d.repo])
    cs = reach([d.id[x] for x in r], lambda i: d.use[i]); U[t] = cs
    ms = {d.modof(d.mod[i], j) for i in cs for j in d.use[i]} | {d.mod[i] for i in cs if i not in d.also}
    show(t+' by imports', cl); show(t+' used', ms, cs)
    show(t+' whole modules kept', reach(ms, lambda m: MU[m]))
A = set().union(*U.values()); M = {d.modof(d.mod[i], j) for i in A for j in d.use[i]} | {d.mod[i] for i in A if i not in d.also}
show('all, by imports', d.mods); show('all, used', M, A); W = reach(M, lambda m: MU[m]); show('all, whole modules kept', W)
pathlib.Path(sys.argv[1], 'used.txt').write_text('\n'.join(sorted(M)))
pathlib.Path(sys.argv[1], 'whole.txt').write_text('\n'.join(sorted(W)))
