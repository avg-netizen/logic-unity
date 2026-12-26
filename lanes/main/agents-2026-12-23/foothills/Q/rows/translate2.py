"""Shorter form of translate.py for limits 0 and 1 only (K = 0): a closed row is ONE point 0(o row); nothing is ever taken away.
c(i) = number of limits 1 among 1..i, W = 1(), base(1) = nothing; base(k+1) = 1(W^c(k)) if k has limit 1, base(k) 1(W^c(k)) if k has limit 0.
 o(S 0(X)) = oS 0(oX)            o(S j(X)) = oS 1(tp j X)
 n b (nothing) = W^b             n b (S 0(X)) = n b S 0(oX)      n b (S j(X)) = W^b 0(o(S j(X)))
 tp k (nothing) = base(k)        tp k (S 0(X)) = tp k S 0(oX)
 tp k (S j(X)), c = c(min(j,k)): c = 0 -> tp k S 0(o(S j(X)));   else tp k S 1(y), y = n (c-1) X if j has limit 1, j <= k and no child l >= 1 of X has c(min(l,j)) > 0,
                                                                                    y = n (c-1) (S j(X)) otherwise
python3 translate2.py LEN LIST"""
import sys
from functools import lru_cache
W = (1, ())
def tr(lim):
    m = [0] + list(lim); c = lambda i: sum(m[1:i + 1])
    def base(k): return () if k == 1 else (() if m[k - 1] else base(k - 1)) + ((1, (W,) * c(k - 1)),)
    flag = lambda j, X: any(l and c(min(l, j)) for l, _ in X)
    @lru_cache(None)
    def o(r):
        if not r: return ()
        j, X = r[-1]; return o(r[:-1]) + ((0, o(X)) if j == 0 else (1, tp(j, X)),)
    @lru_cache(None)
    def n(b, r):
        if not r: return (W,) * b
        j, X = r[-1]; return n(b, r[:-1]) + ((0, o(X)),) if j == 0 else (W,) * b + ((0, o(r)),)
    @lru_cache(None)
    def tp(k, r):
        if not r: return base(k)
        j, X = r[-1]; q = tp(k, r[:-1])
        if j == 0: return q + ((0, o(X)),)
        e = c(min(j, k))
        if e == 0: return q + ((0, o(r)),)
        return q + ((1, n(e - 1, X if m[j] and j <= k and not flag(j, X) else r)),)
    return o
if __name__ == "__main__":
    from rowrank import parse, word
    from test_words import words
    import limtop
    lim = [int(x) for x in sys.argv[2].split(",")]; t = tr(lim); f = limtop.rule(lim); N = bad = 0
    for w in words(int(sys.argv[1]), len(lim) + 1):
        r = parse(w); N += 1; x = t(r)
        if f.un(x) != f(r): bad += 1; bad < 4 and print("  differs", w, word(x), word(f.un(x)), word(f(r)))
    print(lim, N, "words; differ:", bad, flush=True)
