"""translate2.py with K kinds without limit below: lists none K times, then limits 0 and 1.  H = K+1, W = H(), closed points have kind K.
python3 translate3.py LEN LIST"""
import sys
from functools import lru_cache
def tr(lim):
    K = 0
    while K < len(lim) and lim[K] is None: K += 1
    H = K + 1; W = (H, ()); m = [0] * (K + 1) + list(lim[K:]); c = lambda i: sum(m[1:i + 1])
    def base(k): return () if k <= H else (() if m[k - 1] else base(k - 1)) + ((H, (W,) * c(k - 1)),)
    flag = lambda j, X: any(l > K and c(min(l, j)) for l, _ in X)
    @lru_cache(None)
    def o(r):
        if not r: return ()
        j, X = r[-1]; return o(r[:-1]) + ((j, o(X)) if j <= K else (H, tp(j, X)),)
    @lru_cache(None)
    def n(b, r):
        if not r: return (W,) * b
        j, X = r[-1]; return n(b, r[:-1]) + ((j, o(X)),) if j <= K else (W,) * b + ((K, o(r)),)
    @lru_cache(None)
    def tp(k, r):
        if not r: return base(k)
        j, X = r[-1]; q = tp(k, r[:-1])
        if j <= K: return q + ((j, o(X)),)
        e = c(min(j, k))
        if e and m[j] and j <= k and not flag(j, X): return q + ((H, n(e - 1, X)),)
        return q + ((K, o(r)) if e == 0 else (H, (W,) * (e - 1) + ((K, o(r)),)),)
    return o
if __name__ == "__main__":
    from rowrank import parse, word
    from test_words import words
    import limtop
    lim = [None if x == "n" else int(x) for x in sys.argv[2].split(",")]; t = tr(lim); f = limtop.rule(lim); N = bad = 0
    for w in words(int(sys.argv[1]), len(lim) + 1):
        r = parse(w); N += 1; x = t(r)
        if f.un(x) != f(r): bad += 1; bad < 4 and print("  differs", w, word(x), word(f.un(x)), word(f(r)))
    print(lim, N, "words; differ:", bad, flush=True)
