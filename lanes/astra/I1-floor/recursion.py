"""Look inside the new part of actual M children. Bounded evidence only."""
from check import reach, length, M, case, local
from collections import Counter
import sys


def cut(p, k):
    return p[0][:k], p[1][:k]


def tag(q):
    t = q[0][-1]
    if len(t) == 4:
        return 'pair' if t[1] == length(q)-1 and len(q[0][-2]) == 5 else 'entry'
    return {5:'root', 6:'node', 7:'cap'}[len(t)]


def test(nodes, size):
    seen = set()
    counts = Counter()
    examples = {}
    for p in reach(nodes, size):
        for k in range(3, length(p)+1):
            q = cut(p,k)
            if q in seen:
                continue
            seen.add(q)
            if case(q) != 'M':
                continue
            t = tag(q)
            r = M(q)
            if t == 'pair' and case(r)=='M':
                assert tag(r)=='cap'
                r = M(r)
                t = 'fused'
            for i in range(k+1,length(r)+1):
                s = cut(r,i)
                if case(s)!='M':
                    continue
                u = tag(s)
                counts[t,u] += 1
                if t == u or (t,u)==('fused','pair'):
                    examples[t] = min(examples.get(t,(99999,)),(k,q[0],r[0][k-1:i]))
    print('prefixes',len(seen))
    print(counts)
    for t,(k,w,d) in sorted(examples.items()):
        print(t,k,w,'added',d)


if __name__ == '__main__':
    if sys.argv[1:] == ["deletion"]:
        for n in range(1, 8):
            for p in local(n):
                if tag(p) == "pair" and case(M(p)) == "del":
                    print(n, p)
                    sys.exit()
    else:
        test(*map(int,sys.argv[1:]))
