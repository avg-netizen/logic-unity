"""Is T a translation of the words of a list `lim` into words without limits?  T: row -> row.
down: T(call) < T(w);   left: each call without limits of T(w) is <= T(some call of w).  Both for all words = equal ranks (as in RoadFootLimitTop.rank_o)."""
import sys
from rowrank import parse, word, nf, call as free
from limits import call
from test_words import words
def test(T, lim, ws, N=3, M=6, show=6, name=""):
    n = down = left = 0
    for w in ws:
        if len(w) < 2 and w[0] == 0 and len(w) == 1: continue
        n += 1; t = T(parse(w)); v = nf(t); tw = word(t)
        c = [nf(T(parse(call(w, i, lim)))) for i in range(M if w[-1] else 1)]
        b = [i for i in range(len(c)) if not c[i] < v]
        if b:
            down += 1
            if down <= show: print("  not down", w, "->", tw, "call", b[0], word(c[b[0]]))
        top = max(c); g = [i for i in range(N) if tw and not nf(parse(free(tw, i))) <= top]
        if g:
            left += 1
            if left <= show: print("  left out", w, "->", tw, "call", g[0], free(tw, g[0])[:14], "top", word(top)[:14])
    print(name or lim, n, "words; not down", down, "; left out", left, flush=True); return down + left
