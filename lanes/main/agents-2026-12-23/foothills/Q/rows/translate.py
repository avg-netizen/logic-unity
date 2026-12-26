"""tr: words with limits (none K times, then limits 0 and 1) -> words WITHOUT limits, by recursion on the word, no normal forms and no comparison.
Claim (tested here): the rank of w with the limits is the rank of tr(w) without limits.
Row = contents of a point.  H = K+1, W = the point H() ; children are written kind(contents).
 out(r), contents of a point of kind <= K:  k(Z), k <= K -> k(out Z);   k(Z), k > K -> H(top(k,Z) without a first W)
 num(r), the row closed on level K:         k(Z), k <= K -> k(out Z);   k(Z), k > K -> K(out(r up to this child))
 top(k,Z) = base(k), then for each child j(S) of Z:  j <= K -> j(out S);   else, c = number of limits 1 among K+1..min(j,k):
     v = low if j has limit 1 and j <= k, else num(Z up to this child);   c > 0 -> H(c-1 times W, v);   c = 0 -> all children of kind <= K go, v comes
 low(P,j,S) = contents S of j behind P: children l(U) with l <= K -> l(out U); from the first l on with a limit 1 among K+1..min(l,j): num(P j(S up to l));
     before that, l > K -> num(S up to l)
python3 translate.py LEN LIST   |   python3 translate.py random LEN COUNT SEED LIST   |   python3 translate.py word LIST a,b,c"""
import sys
from functools import lru_cache
def tr(lim):
    K = 0
    while K < len(lim) and lim[K] is None: K += 1
    H = K + 1; W = (H, ()); m = [None] + list(lim); one = lambda k: sum(m[K + 1:k + 1])
    def base(k):
        c = one(k - 1); e = 0
        for i in range(H, k): e = 0 if m[i] else e + 1
        return ((H, (W,) * c),) * (1 + e)
    @lru_cache(None)
    def out(r):
        o = ()
        for k, Z in r:
            if k <= K: o += ((k, out(Z)),)
            else: y = top(k, Z); o += ((H, y[1:] if y[0] == W else y),)
        return o
    @lru_cache(None)
    def num(r): return tuple((k, out(Z)) if k <= K else (K, out(r[:i + 1])) for i, (k, Z) in enumerate(r))
    @lru_cache(None)
    def top(k, Z):
        o = base(k)
        for i, (j, S) in enumerate(Z):
            if j <= K: o += ((j, out(S)),); continue
            c = one(min(j, k)); v = low(Z[:i], j, S) if m[j] and j <= k else num(Z[:i + 1])
            o = o + ((H, (W,) * (c - 1) + v),) if c else tuple(t for t in o if t[0] == H) + v
        return o
    @lru_cache(None)
    def low(P, j, S):
        o = (); p = False
        for i, (l, U) in enumerate(S):
            p = p or l > K and one(min(l, j)) > 0
            o = num(P + ((j, S[:i + 1]),)) if p else num(S[:i + 1]) if l > K else o + ((l, out(U)),)
        return o
    out.K = K; return out
if __name__ == "__main__":
    from rowrank import parse, word
    from test_words import words
    import limits, limtop
    P = lambda s: [None if x == "n" else int(x) for x in s.split(",")]; rnd = sys.argv[1] == "random"; lim = P(sys.argv[-1] if rnd else sys.argv[2]); t = tr(lim)
    if sys.argv[1] == "word":
        w = tuple(map(int, sys.argv[3].split(","))); print(sys.argv[2], ":", *w, "->", *word(t(parse(w))))
    else:
        f = limtop.rule(lim); n = bad = lg = 0
        def some(L, C, S):
            import random
            random.seed(S)
            for _ in range(C):
                w = [0]
                for _ in range(random.randint(2, L - 1)):
                    v = w[random.randrange(max(0, len(w) - 4), len(w))] + random.randint(1, len(lim) + 1); i = len(w) - 1
                    while w[i] >= v: i -= 1
                    if v - w[i] <= len(lim) + 1: w.append(v)
                yield tuple(w)
        for w in some(*map(int, sys.argv[2:5])) if rnd else words(int(sys.argv[1]), len(lim) + 1):
            r = parse(w); n += 1; x = t(r); lg = max(lg, len(word(x)))
            if f.un(x) != f(r):
                bad += 1; bad < 4 and print("  differs", w, word(x), word(f.un(x)), word(f(r)))
        print(lim, n, "random words;" if rnd else "words;", "tr(w) without limits has not the value of w:", bad, "; longest image", lg, flush=True)
