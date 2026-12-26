"""random words, one step each: python3 pairslim.py LEN COUNT SEED LIST [module]: a step must go down; and of two words the next step of the greater
must not all stay below the smaller by more than the copies tried (reported as 'gap', only a hint)"""
import sys, random, importlib
from rowrank import parse
from limits import call
L, C, S = map(int, sys.argv[1:4]); lim = [None if x == "n" else int(x) for x in sys.argv[4].split(",")]
key = importlib.import_module(sys.argv[5] if len(sys.argv) > 5 else "limits").rule(lim)
random.seed(S); J = len(lim) + 1
def rnd(l):
    w = [0]
    while len(w) < l:
        p = random.randrange(max(0, len(w) - 4), len(w)); v = w[p] + random.randint(1, J)
        i = len(w) - 1
        while w[i] >= v: i -= 1
        if v - w[i] <= J: w.append(v)
    return tuple(w)
bad = gap = 0; W = []
for _ in range(C):
    w = rnd(random.randint(3, L)); x = key(parse(w))
    for n in (0, 1, 2, 3):
        c = call(w, n, lim)
        if not key(parse(c)) < x: bad += 1; print("not down", w, "->", c); break
    W.append((x, w))
random.shuffle(W)
for (x, a), (y, b) in zip(W[::2], W[1::2]):
    if x == y: continue
    if x < y: x, a, y, b = y, b, x, a
    if all(key(parse(call(a, n, lim))) < y for n in (6, 9)): gap += 1; print("gap", a, "over", b)
print(lim, C, "random words up to", L, "letters: not down", bad, "; gap", gap, flush=True)
