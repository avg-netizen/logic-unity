"""Bounded raw checks accompanying REPORT-12. No ordinal calculations."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] /
                       'tracks/A-reflection-algebra/code'))
import blp as b


def pattern(*rows):
    return (b.ZERO[0] + tuple(r for r, _ in rows),
            b.ZERO[1] + tuple(l for _, l in rows))


def show(p, start):
    print(b.case(p), list(zip(*p))[start:])


root = ((0, 1, 2, 3, 4), 2)
for k in (2, 3, 4):
    tape = pattern(root, *(((2, 3, n, n+1), 1) for n in range(4, k+4)))
    p = tape
    for count in range(20):
        if b.case(p) != 'M':
            break
        p = b.M(p)
        if k == 3 and count == 1:
            prefix = p[0][:-1], p[1][:-1]
            print('stage 2 without last row, then M')
            show(prefix, 2)
            show(b.M(prefix), 10)
    else:
        count = 20
    print('tape', k, 'moves', count, 'case', b.case(p))

for rows in [(((2, 4, 5), 1),), (((3, 4, 5), 1), ((3, 4, 5, 6), 1))]:
    p = pattern(root, *rows)
    show(p, 2)
    show(b.M(p), 2)

prefix = pattern(root, ((0, 1, 2, 3, 4, 5), 3), ((0, 1, 2, 5, 6), 2),
                 (tuple(range(8)), 3))
outside = prefix[0] + ((3, 4, 5, 7, 8),), prefix[1] + (2,)
print('prefix, M, M')
for p in (prefix, b.M(prefix), b.M(b.M(prefix))):
    show(p, 2)
print('outside, M')
show(outside, 2)
show(b.M(outside), 2)
