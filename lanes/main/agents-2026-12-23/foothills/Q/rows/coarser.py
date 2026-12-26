"""Is the order with limits B a coarsening of the order with limits A?  python3 coarser.py LEN A B: neighbours in the order A must be <= in the order B"""
import sys
from rowrank import parse
from limlast import rule
from test_words import words
p = lambda s: [None if x == "n" else int(x) for x in s.split(",")]
a, b = p(sys.argv[2]), p(sys.argv[3]); f, g = rule(a), rule(b)
W = [(f(r), g(r), w) for w in words(int(sys.argv[1]), len(a) + 1) for r in [parse(w)]]; W.sort(key=lambda t: (t[0], t[1]))
rev = same = 0; hi = None
i = 0
while i < len(W):
    j = i
    while j < len(W) and W[j][0] == W[i][0]: j += 1
    lo = W[i]; top = W[j - 1]
    if top[1] != lo[1]: same += 1; (same < 3) and print("  equal in A, not in B:", lo[2], top[2])
    if hi and lo[1] < hi[1]: rev += 1; (rev < 3) and print("  swapped:", hi[2], "<", lo[2], "in A, > in B")
    if hi is None or top[1] > hi[1]: hi = top
    i = j
print("A", a, "B", b, len(W), "words; swapped", rev, ", equal in A only", same, "; ranks", len({t[0] for t in W}), len({t[1] for t in W}), flush=True)
