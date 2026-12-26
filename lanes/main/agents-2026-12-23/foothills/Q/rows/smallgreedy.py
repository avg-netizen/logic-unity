"""python3 smallgreedy.py l1,l2 S [LMAX]: every normal term below the size (<= S points) is the value of a word REACHED from 0 N.
The word is found letter by letter: the greatest letter that keeps the word reached and its value <= the term."""
import sys
import smallreach as r
from rowrank import parse
lim, N, f, o = r.lim, r.N, r.o.f, r.o
LM = int(sys.argv[3]) if len(sys.argv) > 3 else 40
memo = {}
def ok(w):
    if w not in memo: memo[w] = r.reached(w)
    return memo[w]
def greedy(t):
    w = ()
    while len(w) < LM:
        for a in range((w[-1] + N - 1) if w else 0, -1, -1):
            x = w + (a,)
            if f(parse(x)) <= t and ok(x): w = x; break
        else: return None, w
        if f(parse(w)) == t: return w, w
    return None, w
miss = []; new = []; L = 0; prev = None; dis = 0
for t, b in zip(r.T, r.B):
    if not t: continue
    if ok(b): w = b
    else:
        w, z = greedy(t)
        if w is None: miss.append((b, z)); continue
        new.append((b, w))
    L = max(L, len(w)); dis += prev is not None and not prev < w; prev = w
print(lim, "terms", len(r.T) - 1, "| word reached", len(r.T) - 1 - len(miss), "| by search", len(new), new[:3], "| longest", L, "| order wrong", dis, "| missed", len(miss), miss[:2], flush=True)
