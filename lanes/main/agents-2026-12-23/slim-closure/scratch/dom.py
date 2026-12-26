"""Which single lemma brings in most: dominators in the graph of constants. dom.py <out dir> [theorems by full name]
For c: lines of the used declarations that are reached only through c."""
import sys, pathlib, collections
sys.path.insert(0, str(pathlib.Path(__file__).parent)); sys.dont_write_bytecode = True
from load import *
d = load(sys.argv[1]); d.use[-1] = []
sh = lambda n: n.replace('LogicUnity.CrossRepo.', '')
def doms(root_ids):
    d.use[-1] = root_ids; order, seen, st = [], {-1}, [(-1, iter(d.use[-1]))]
    while st:
        x, it = st[-1]
        for y in it:
            if y not in seen: seen.add(y); st.append((y, iter(d.use[y]))); break
        else: order.append(x); st.pop()
    num = {x: i for i, x in enumerate(order)}; pred = collections.defaultdict(list)
    for x in order:
        for y in d.use[x]: pred[y].append(x)
    idom = {-1: -1}; ch = True
    while ch:
        ch = False
        for x in reversed(order[:-1]):
            n = None
            for p in pred[x]:
                if p in idom:
                    if n is None: n = p; continue
                    a, b = p, n
                    while a != b:
                        while num[a] < num[b]: a = idom[a]
                        while num[b] < num[a]: b = idom[b]
                    n = a
            if idom.get(x) != n: idom[x] = n; ch = True
    ln, cnt = collections.Counter(), collections.Counter()
    for x in order[:-1]:
        a, b = d.rng[x]; w = b-a+1 if a else 0; y = x
        while y != -1: ln[y] += w; cnt[y] += 1; y = idom[y]
    return ln, cnt, idom
if len(sys.argv) > 2: ROOTS = {n.rsplit('.', 1)[-1]: [n] for n in sys.argv[2:]}   # other theorems by full name
for t in list(ROOTS)+['all']:
    ids = [d.id[x] for x in (ROOTS[t] if t != 'all' else sum(ROOTS.values(), []))]
    ln, cnt, idom = doms(ids); print('#####', t, 'lines (nested declarations counted twice)', sum(1 for _ in cnt), 'constants')
    k = 0; shown = {}
    for c, l in ln.most_common():
        if c in ids or c == -1: continue
        p = idom[c]
        if p in ln and p not in ids and ln[p] < 1.08*l: continue   # nearly the same as its parent
        print(f"   {l:6d} lines {cnt[c]:5d} constants: {sh(d.name[c])} [{sh(d.mod[c])}]"); k += 1
        if k == 14: break
