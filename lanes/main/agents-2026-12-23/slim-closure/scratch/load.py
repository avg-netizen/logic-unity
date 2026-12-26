"""Common tables. load(out dir)."""
import pathlib, collections
class D: pass
def load(o):
    o = pathlib.Path(o); d = D()
    d.repo, d.lines, d.file = {}, {}, {}
    for l in open(o/'mods.tsv'):
        m, n, k, f = l.rstrip('\n').split('\t'); d.repo[m], d.lines[m], d.file[m] = n, int(k), f
    d.mods = sorted(d.repo); d.imp = {}
    for l in open(o/'imports.tsv'):
        m, i = l.rstrip('\n').split('\t'); d.imp[m] = i.split()
    d.mod, d.name, d.kind, d.rng, d.use, d.id, d.dup = {}, {}, {}, {}, {}, {}, 0
    d.also = collections.defaultdict(set)
    d.own = collections.defaultdict(list)
    for l in open(o/'deps.tsv'):
        i, m, k, a, b, n, u = l.rstrip('\n').split('\t'); i = int(i); m = d.mods[int(m)]
        if i in d.mod: d.dup += 1; d.also[i].add(m); continue
        d.mod[i], d.name[i], d.kind[i], d.rng[i], d.use[i], d.id[n] = m, n, k, (int(a), int(b)), [int(x) for x in u.split()], i
        d.own[m].append(i)
    # a name made in several modules (equation lemmas): the user's own module if it has it, else the first one below it
    below = {}
    def bel(m):
        if m not in below: below[m] = reach([m], lambda x: [y for y in d.imp[x] if y in d.repo])
        return below[m]
    def modof(m, i):
        if i not in d.also: return d.mod[i]
        c = d.also[i] | {d.mod[i]}
        return m if m in c else next((x for x in sorted(c) if x in bel(m)), d.mod[i])
    d.modof = modof
    return d
def reach(start, nxt):
    s, st = set(), list(start)
    while st:
        x = st.pop()
        if x in s: continue
        s.add(x); st += nxt(x)
    return s
ROOTS = {'orderThree': ['LogicUnity.OrderThree.orderThree'], 'strength': ['LogicUnity.Strength.strength'], 'coreTwo': ['LogicUnity.CoreTwo.coreTwo'],
         'compensOne': ['LogicUnity.CompensOne.compensOne'], 'romega': ['LogicUnity.Romega.romega']}
MODROOT = {'orderThree': 'RoadOrderThreePlainProof', 'strength': 'RoadStrengthPlainProof', 'coreTwo': 'RoadCoreTwoPlainProof', 'compensOne': 'RoadCompensOnePlainProof', 'romega': 'RoadRomegaPlainProof'}
