"""random deep words with jumps <= J"""
import random
def rnd(L, C, S, J, back=4):
    random.seed(S); seen = set()
    for _ in range(C):
        w = [0]
        for _ in range(random.randint(2, L)):
            i0 = random.randrange(max(0, len(w) - back), len(w)); v = w[i0] + random.randint(1, J); i = len(w) - 1
            while w[i] >= v: i -= 1
            if v - w[i] <= J: w.append(v)
        w = tuple(w)
        if w not in seen: seen.add(w); yield w
