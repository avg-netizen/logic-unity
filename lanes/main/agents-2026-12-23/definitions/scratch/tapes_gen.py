#!/usr/bin/env python3
"""tapes_gen.py DIR: writes DIR/in.txt (tapes, one a line) and DIR/py.txt (what tapes.py says)."""
import sys, random, itertools, collections
from tapes import *
D = sys.argv[1]; rnd = random.Random(20261223)
B = [((0,1,2),1), ((0,1,2,3),1)]
def steps(n): return [s for s in range(0, n+1) if step_fits(n, s)]
def rows_at(i): return [(c+(i,i+1), s) for k in range(1, i+1) for c in itertools.combinations(range(i), k) for s in steps(k+2)]
def every(n):
    Ps = [B]
    for i in range(3, n+1):
        R = rows_at(i); Ps = [P+[r] for P in Ps for r in R]
    return Ps
sets = {}
for n in range(2, 7): sets["valid, all with %d rows" % n] = every(n)

def rand_row(i, kind):
    if kind == 0: k = rnd.randint(1, i); c = rnd.sample(range(i), k)
    elif kind == 1: c = [0,1,2] + rnd.sample(range(3, i), min(i-3, rnd.randint(0, 5))) if i > 3 else [0,1,2]
    elif kind == 2: c = rnd.sample(range(i), min(i, rnd.randint(1, 6)))
    else: lo = max(0, i-rnd.randint(2, 9)); c = rnd.sample(range(lo, i), rnd.randint(1, i-lo))
    c = tuple(sorted(c)); return (c+(i,i+1), rnd.choice(steps(len(c)+2)))
def rand_tape(n):
    kinds = rnd.choice([[0],[1],[2],[3],[1,2],[1,3],[1,2,3],[0,1,2,3]])
    P = list(B)
    for i in range(3, n+1): P.append(rand_row(i, rnd.choice(kinds)))
    return P
sets["valid, random with 7 to 60 rows"] = [rand_tape(rnd.randint(7, 60)) for _ in range(40000)]
# rows that can be copied: draw the last row again until a rule from 3 on applies
hard = []
while len(hard) < 40000:
    P = rand_tape(rnd.randint(7, 45))
    for _ in range(30):
        if rule(P) >= 3: hard.append(P); break
        P = P[:-1] + [rand_row(len(P), rnd.randint(0, 3))]
sets["valid, random with 7 to 45 rows, not under rule 2"] = hard
# along calls: from random tapes, always to a random call
walk = []
while len(walk) < 60000:
    P = rnd.choice(hard)
    for _ in range(40):
        P = call(P, rnd.randint(0, 1) if rule(P) == 4 else 0)
        if P is None or len(P) > 150: break
        walk.append(P)
sets["valid, met on random runs of calls (up to 150 rows)"] = walk
# not valid: one change in a valid tape
def damage(P):
    P = [(list(t), s) for t, s in P]; i = rnd.randrange(len(P)); t, s = P[i]; k = rnd.randrange(6)
    if k == 0: s = max(0, s+rnd.choice([-1, 1]))
    elif k == 1: t[rnd.randrange(len(t))] += rnd.choice([1, 2])
    elif k == 2: del t[rnd.randrange(len(t))]
    elif k == 3: t.insert(rnd.randrange(len(t)+1), rnd.randrange(len(P)+2))
    elif k == 4: rnd.shuffle(t)
    else: return [(tuple(t), s) for t, s in P[:i]+P[i+1:]]
    P[i] = (t, s); return [(tuple(t), s) for t, s in P]
sets["one random change in a valid tape (only validity compared)"] = [damage(rnd.choice(sets["valid, all with 5 rows"] + hard[:4000])) for _ in range(60000)]
tot = collections.Counter()
with open(D+"/in.txt", "w") as f, open(D+"/py.txt", "w") as g:
    for name, Ps in sets.items():
        c = collections.Counter(); seen = set()
        for P in Ps:
            s = show(P)
            if s in seen or not s: continue
            seen.add(s); f.write(s+"\n")
            v = valid(P)
            if v:
                k = rule(P); c["rule %d" % k] += 1; m = 3 if k == 4 and len(P) <= 60 else 2
                g.write("|".join(["1", str(k)] + [show(call(P, i)) for i in range(m)]) + "\n")
            else: c["not valid"] += 1; g.write("0\n")
        print("%s: %d different tapes; %s" % (name, len(seen), ", ".join("%s: %d" % x for x in sorted(c.items()))))
        tot["all"] += len(seen)
print("lines:", tot["all"])
