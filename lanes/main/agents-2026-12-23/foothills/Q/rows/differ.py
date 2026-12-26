"""do two lists order the words in the same way?  python3 differ.py LEN LIST1 LIST2 [module1 module2]: first pairs that are ordered differently"""
import sys, importlib
from rowrank import parse
from test_words import words
p = lambda s: [None if x == "n" else int(x) for x in s.split(",")]
a, b = p(sys.argv[2]), p(sys.argv[3]); M = sys.argv[4:6] if len(sys.argv) > 5 else ["limits"] * 2
f, g = [importlib.import_module(m).rule(l) for m, l in zip(M, (a, b))]
W = sorted(((f(parse(w)), g(parse(w)), w) for w in words(int(sys.argv[1]), len(a) + 1)), key=lambda t: (len(t[2]), t[2]))
n = 0; S = []
for x, y, w in W:
    for x2, y2, w2 in S:
        c, d = (x > x2) - (x < x2), (y > y2) - (y < y2)
        if c != d:
            n += 1
            if n <= 8: print(w, "to", w2, a, "<=>"[c + 1], b, "<=>"[d + 1])
    S.append((x, y, w))
print(a, b, len(W), "words,", n, "pairs differ")
