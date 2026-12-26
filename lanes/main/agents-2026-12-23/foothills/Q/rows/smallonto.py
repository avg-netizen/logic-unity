"""Size of 0 N, N = number of limits + 2, for limits 0 and 1.   python3 smallonto.py l1,l2 S
Every normal value with one kind without limit and at most S points that lies below the claimed size comes from a word; the word is built by `back`:
no point of kind >= 1 stands above two others there, so the limits are never felt.  Also: no value of a word with <= 5 letters reaches the size."""
import sys
from rowrank import parse, word
from test_words import words
import limits, limsmall
lim = [int(x) for x in sys.argv[1].split(",")]; S = int(sys.argv[2]); n = len(lim)
f = limsmall.rule(lim).E0; g0 = limits.rule([None]).V; g = lambda r: g0(0, r); W = (1, ())
one = lambda k: sum(lim[:k])
def base(k):
    c = one(k - 1); e = 0
    for i in range(1, k): e = 0 if lim[i - 1] else e + 1
    return ((1, (W,) * c),) * (1 + e)
def top_of(k): b = base(k); return (1, b[1:] if b[0] == W else b)
size = g((top_of(n + 1),))                                      # a sum of points of kind 0, like all values
def rows(s, memo={}):
    """rows with exactly s points, kinds 0 and 1, each row not increasing"""
    if s == 0: return [()]
    if s not in memo:
        o = []
        for a in range(1, s + 1):
            for x in rows(a - 1):
                for k in (0, 1):
                    for R in rows(s - a):
                        if not R or R[0] <= (k, x): o.append(((k, x),) + R)
        memo[s] = o
    return memo[s]
def kind_of(c): return min(k for k in range(1, n + 1) if one(k) == c)
def back(v):
    """a word (row) with the value v"""
    o = ()
    for k, x in v:
        if k == 0: o += ((0, back(x)),); continue
        y = x if x and x[0] > W else (W,) + x                     # exponent, first Omega written
        j = max(i for i in range(1, n + 1) if base(i) <= y); b = base(j)
        Z = ()
        for t, u in y[len(b):] if y[:len(b)] == b else y:         # else the base is absorbed
            if t == 0: Z += ((0, back(u)),); continue
            c = 1
            while u and u[0] == W: u = u[1:]; c += 1
            Z += ((kind_of(c), back(u)),)
        o += ((j, Z),)
    return o
if __name__ == "__main__":
    big = [w for w in words(5, n + 1) if not f(parse(w)) < size]
    T = [t for s in range(S + 1) for t in rows(s) if all(e[0] == 0 for e in t) and t < size and g(t) == t]
    bad = []
    for t in T:
        try: b = back(t); ok = f(b) == t
        except (ValueError, RecursionError) as e: b = repr(e); ok = False
        if not ok: bad.append((t, b))
    print(lim, "size: the word", *word(size), "| words reaching it:", len(big), "| normal values below it with <=", S, "points:", len(T), "| not hit by `back`:", len(bad))
    for t, b in bad[:6]: print("   ", *word(t), "| back:", b if isinstance(b, str) else word(b), "" if isinstance(b, str) else word(f(b)))
