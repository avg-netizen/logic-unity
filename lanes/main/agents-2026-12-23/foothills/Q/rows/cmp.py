"""the rule for one list, the calls of another: python3 cmp.py LEN COPIES RULELIST CALLLIST"""
import sys
from testlim import run
from limits import rule
p = lambda s: [None if x == "n" else int(x) for x in s.split(",")]
run(int(sys.argv[1]), int(sys.argv[2]), p(sys.argv[4]), rule(p(sys.argv[3])), 5)
