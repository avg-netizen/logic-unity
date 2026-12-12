"""Seeded comparison with the literal model. Run with python3 -B."""
from collections import Counter
from pathlib import Path
from random import Random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tracks/A-reflection-algebra/code"))
import blp

# No names for root, one for pointer, (step, explicit names) for transients.
def enc(w):
    rows, steps = map(list, blp.ZERO)
    for i, (l, args) in enumerate(w, 3):
        rows.append(((0, 1, 2) if not l else ()) + args + (i, i+1))
        steps.append(l or (2 + len(args)))
    return tuple(rows), tuple(steps)

def move(w, m):
    n = len(w)+2
    l, args = w[-1]
    out = w[:-1]
    if not l and not args:
        return out
    if l:
        k = len(args)-l
        c, d = (args+(n,))[k:k+2]
        moved = dict(zip(args[:k], args[l:]))
        block = w[c-3:d-3]
        if any(args[0] <= x < c and x not in moved for _, a in block for x in a):
            return out
        def f(x):
            return x+n-c if x >= c else moved.get(x,x)
        return out + [(s, tuple(map(f,a))) for s,a in block]
    p, = args
    block = out[p-3:]
    for j in range(1,2**(m+1)):
        out.extend((s,tuple(x if x<p else x+j*len(block) for x in a)) for s,a in block)
    return out

def check(w,m):
    p = enc(w)
    assert blp.is_blp(p)
    k = blp.case(p)
    if k == 'M':
        q = blp.M(p)
        assert q == blp.copied(p)
    elif k == 'limit':
        q = blp.E(p,m+1)
    else:
        q = blp.delete(p)
    assert q == enc(move(w,m)) and blp.is_blp(q)
    return k

if __name__ == '__main__':
    rng = Random(732)
    counts = Counter()
    for _ in range(30000):
        w = []
        for n in range(3,rng.randrange(4,21)):
            k = rng.choice([k for k in [0,1,1,2,4,4,6,8,10] if k<=n-3])
            l = 0 if k<2 else 1 if k==2 else k//2+rng.randrange(2)
            w.append((l,tuple(sorted(rng.sample(range(3,n),k)))))
        counts[check(w,rng.randrange(3))] += 1
    print(counts)
    for l, args, j in [(2,(3,4,5,6),4),(3,(3,5,6,7),3)]:
        root = (0,())
        w = [root,root,(0,(j,)),root,root,(l,args)]
        assert check(w,0)=='M'
        print(w[-1],w[2],'=>',move(w,0)[-1])
    w = [root,root,(1,(3,4)),root,(2,(3,4,5,6))]
    assert check(w,0)=='M'
    print(w[-1],w[2],'=>',move(w,0)[-1])
