"""python3 testlim.py LEN COPIES l1,l2,...   (limits of kind 1, 2, ...; n = none)   [module with rule, default limits]"""
import sys, bisect, importlib
from rowrank import parse
from limits import call
from test_words import words
def run(L, K, lim, key, show=6):
    W = list(words(L, len(lim) + 1)); V = {w: key(parse(w)) for w in W}
    vals = sorted(set(V.values())); rep = {}
    for w in W: rep.setdefault(V[w], w)
    b1 = b2 = 0
    for w in W:
        x = V[w]; mx = ()
        for n in range(K + 1):
            c = call(w, n, lim); y = key(parse(c)) if c else (); mx = max(mx, y)
            if not y < x: b1 += 1; (b1 <= show) and print("  not down", w, "->", c); break
        i = bisect.bisect_left(vals, x)
        if i and vals[i - 1] > mx: b2 += 1; (b2 <= show) and print("  left out", w, "below:", rep[vals[i - 1]])
    print(lim, f"L={L} K={K}: {len(W)} words, {len(vals)} ranks; not down {b1}, left out {b2}", flush=True)
if __name__ == "__main__":
    lim = [None if x == "n" else int(x) for x in sys.argv[3].split(",")]
    rule = importlib.import_module(sys.argv[4] if len(sys.argv) > 4 else "limits").rule
    run(int(sys.argv[1]), int(sys.argv[2]), lim, rule(lim))
