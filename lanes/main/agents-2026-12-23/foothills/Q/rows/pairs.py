"""random long words: every step goes down; whatever is smaller is reached by some step. python3 pairs.py LEN J COUNT SEED"""
import sys, random
from rowrank import *
sys.setrecursionlimit(100000)
L, J, C, S = map(int, sys.argv[1:5]); random.seed(S)
def rnd(n):
    w = [0]
    while len(w) < n:
        a = random.randint(0 if random.random() < .1 else 1, w[-1] + J) if random.random() < .5 else w[-1] + random.randint(1 - (w[-1] > 1), J)
        p = [x for x in w if x < a]
        if a == 0 or a - p[-1] <= J: w.append(a)
    return tuple(w)
def near(w):
    """a word that shares much with w or with a call of w"""
    v = list(w)
    if random.random() < .6: v = call(v, random.randint(0, 2))[:L + 6]
    for _ in range(random.randint(1, 3)):
        if len(v) > 1:
            i = random.randrange(1, len(v)); q = random.random()
            if q < .5: v = v[:i]
            elif q < .8: v = v[:i] + [max(0, v[i] - 1)] + v[i + 1:]
            else: v = v[:i] + list(rnd(4))[1:]
    for i in range(1, len(v)):
        p = [x for x in v[:i] if x < v[i]]
        if v[i] and v[i] - p[-1] > J: v[i] = p[-1] + J
    return tuple(v) or (0,)
steps = pairs = b1 = b2 = eq = 0
for _ in range(C):
    w = rnd(random.randint(3, L)); x = nf(parse(w)); m = []
    for n in range(4):
        y = nf(parse(call(w, n))); steps += 1; m.append(y)
        if not y < x: b1 += 1; (b1 < 4) and print("not down", w, n)
        if n and y < m[-2]: print("falls in n", w, n)
    for _ in range(4):
        z = near(w); u = nf(parse(z)); v, x1 = w, x
        if u == x: eq += z != w
        if u > x: v, x1, z, u = z, u, w, x
        if u < x1:
            pairs += 1
            if not any(nf(parse(call(v, n))) >= u for n in range(9)): b2 += 1; (b2 < 6) and print("left out", v, "below", z, word(x1), word(u))
print(f"random L<={L} J={J} seed {S}: {steps} steps, not down {b1}; {pairs} pairs, left out {b2}; equal rank, other word: {eq}", flush=True)
