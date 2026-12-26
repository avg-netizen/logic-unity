"""Map of values: list of 0 and none, last bound none  ->  no bounds, one kind for each block a = {u, ..., t}.
C(k, x) = (a+1, 0^(k-u-1)) + Tx for a local kind k > u.   A run (k1,x1) >= (k2,x2) >= ... of such points in a row means "the next one" each time:
it goes to ONE point of kind a with contents (a+1, C1), (a+1, C2), (a+1, C3), ...   (u, x) -> (a, Tx).
Contents of a point of kind t: children of kind u(a+1) get t-u zeros in front of their contents.
python3 swallow.py LEN LIST:  images are normalised by the rule without bounds, then: strictly increasing?"""
import sys
from rowrank import parse
from leandef_ops import add
from limits import rule
from test_words import words
def maps(lim, strict=False):
    n = len(lim); u = [0] + [i + 1 for i, x in enumerate(lim) if x is None]; B = len(u)
    t = [u[b + 1] - 1 if b + 1 < B else n for b in range(B)]
    bl = [max(b for b in range(B) if u[b] <= k) for k in range(n + 1)]
    zeros = lambda i: ((0, ()),) * i
    def con(k, x):
        a = bl[k]; y = U(a, x) if k == t[a] and a + 1 < B else V(x)
        return (((a + 1, zeros(k - u[a] - 1)),) if k > u[a] else ()) + y
    def V(r, c=None):
        o = []; run = None
        for k, x in r:
            a = bl[k]
            if c is not None and k == u[c + 1]: o.append((a, zeros(t[c] - u[c]) + con(k, x))); continue
            if k > u[a]:
                if run == a: o[-1] = (a, o[-1][1] + ((a + 1, con(k, x)),))
                else: o.append((a, ((a + 1, con(k, x)),)))
                run = a
            else: o.append((a, con(k, x))); run = None
        return tuple(o)
    U = lambda b, x: V(x, b)
    return V, B
if __name__ == "__main__":
    lim = [None if x == "n" else int(x) for x in sys.argv[2].split(",")]
    T, B = maps(lim); f0 = rule(lim).V; g0 = rule([None] * (B - 1)).V; f = lambda r: f0(0, r); g = lambda r: g0(0, r); rep = {}
    for w in words(int(sys.argv[1]), len(lim) + 1): rep.setdefault(f(parse(w)), w)
    vals = sorted(rep); im = [g(T(v)) for v in vals]
    b1 = [i for i in range(1, len(vals)) if not im[i - 1] < im[i]]
    for i in b1[:2]: print("  not increasing", rep[vals[i - 1]], rep[vals[i]], "\n     ", vals[i - 1], vals[i], "\n     ", im[i - 1], im[i])
    print(lim, "->", B - 1, "kinds without bound:", len(vals), "ranks; not increasing", len(b1), flush=True)
