"""Size: images of limtop.py strictly below the value of BOUND without limits, and the greatest one.   python3 topsize.py LEN LIST BOUND"""
import sys
from rowrank import parse, word
from test_words import words
import limtop
lim = [None if x == "n" else int(x) for x in sys.argv[2].split(",")]
f = limtop.rule(lim); top = f.un(parse(tuple(map(int, sys.argv[3].split(",")))))
V = {f(parse(w)) for w in words(int(sys.argv[1]), len(lim) + 1)}
print(lim, "values", len(V), "; not normal", sum(f.un(v) != v for v in V), "; not below", sys.argv[3], ":", sum(not v < top for v in V), flush=True)
