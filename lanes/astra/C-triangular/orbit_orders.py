"""Search for crossing constraints on a single upper triangular matrix power.

For a fixed outside context, the value of a word p x^k q as an integer
has the form B*m^k+C. Test its ordinary accelerated Collatz orbits first.
Reachability of the prescribed string encodings is a separate requirement.
"""

from collections import Counter
from functools import lru_cache
from itertools import product


@lru_cache(None)
def affine(word):
    base = 1
    offset = 0
    for ch in word:
        m, b = (2, "ft".index(ch)) if ch in "ft" else (3, int(ch))
        base, offset = m * base, m * offset + b
    return base, offset


def indices_in_orbits(values, horizon):
    index = {value: i for i, value in enumerate(values)}
    pairs = set()
    for i, value in enumerate(values):
        for _ in range(horizon):
            if value == 1:
                break
            value = value // 2 if value % 2 == 0 else (3 * value + 1) // 2
            if value in index:
                pairs.add((i, index[value]))
    return pairs


def disjoint_alternations(pairs):
    chains = {}
    for lo, hi, direction in sorted((min(i, j), max(i, j), i < j) for i, j in pairs):
        best = max((chain for (prev, sign), chain in chains.items()
                    if prev <= lo and sign != direction), key=len, default=())
        candidate = best + ((lo, hi, direction),)
        if len(candidate) > len(chains.get((hi, direction), ())):
            chains[hi, direction] = candidate
    return max(chains.values(), key=len, default=())


def main():
    side = [""] + ["".join(w) for n in range(1, 4) for w in product("ft012", repeat=n)]
    shapes = {affine(w) for w in side}
    prefixes = {m + b for m, b in shapes}
    blocks = ["f", "t", "0", "1", "2", "f1", "t0"]
    counts = Counter()
    best = ()
    best_shape = None
    for x in blocks:
        m, b = affine(x)
        for p in sorted(prefixes):
            for s, c in sorted(shapes):
                values = []
                v = p
                for _ in range(16):
                    values.append(s*v+c)
                    v = m*v+b
                pairs = indices_in_orbits(values, 500)
                chain = disjoint_alternations(pairs)
                counts[len(chain)] += 1
                if len(chain) > len(best):
                    best, best_shape = chain, (x, p, s, c)
    print("Families by maximum number of sign intervals:", sorted(counts.items()))
    print("First longest family (block, prefix value, suffix multiplier, suffix offset):", best_shape)
    print("Intervals (ascending exponent on orbit = True):", best)


if __name__ == "__main__":
    main()
