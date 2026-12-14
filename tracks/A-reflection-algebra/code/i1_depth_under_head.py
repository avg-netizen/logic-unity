"""Option 1, piece 3 (A-R978): do body depths beyond omega occur below `compact 2`?

Part 1.  M-normal forms of the whole-copy tapes T_n = stem4 ++ n pairs
         (`ParamChildBlockCofinality.tape nil n`), and their first expansions.
Part 2.  How a node hung under a copy head expands, with and without children,
         over the prefix compact 1 ++ (3,4,8,9)/1, (3,4,8,9,10)/2.

M calls do not change the rank; "after k M" means M applied until the case is not M.
"""
from blp import *

Z = ((0, 1, 2), (0, 1, 2, 3))
def mk(rows): return (Z + tuple(tuple(r) for r, _ in rows), (1, 1) + tuple(l for _, l in rows))
def pair(x): return [((3,4,x,x+1),1), ((3,4,x,x+1,x+2),2), ((x,x+1,x+2,x+3),1)]
def T(n):
    rows = [((0,1,2,3,4),2), ((0,1,2,3,4,5),3)]
    for k in range(n): rows += pair(5 + 3*k)
    return mk(rows)
def mnf(p):
    k = 0
    while case(p) == 'M': p = M(p); k += 1
    return p, k

print('== Part 1: whole-copy tapes ==')
for n in (1, 2, 3, 4):
    p = T(n); assert is_blp(p)
    q, k = mnf(p)
    print(f'T_{n}: {k} M calls -> {case(q)}, {length(q)} rows; rows after compact 1:')
    print('   ', show((q[0][7:], q[1][7:])))

C1 = [((0,1,2,3,4),2), ((0,1,2,3,4,5),3), ((3,4,5,6),1), ((3,4,5,6,7),2), ((5,6,7,8),1)]
U = [((3,4,8,9),1), ((3,4,8,9,10),2)]
h = [((3,4,8,9,10,11),3)]
def node(p, j): return [((0,1,2,p,j,j+1),3)]
tests = {
    'h;N':             C1+U+h+node(10,11),
    'h;N;N':           C1+U+h+node(10,11)+node(10,12),
    'h;N;N;N':         C1+U+h+node(10,11)+node(10,12)+node(10,13),
    'h;N{leaf}':       C1+U+h+node(10,11)+node(11,12),
    'h;N{leaf,leaf}':  C1+U+h+node(10,11)+node(11,12)+node(11,13),
    'h;N{node{leaf}}': C1+U+h+node(10,11)+node(11,12)+node(12,13),
}
print('== Part 2: nodes under the copy head (rows from the head on) ==')
for name, rows in tests.items():
    p = mk(rows); assert is_blp(p), name
    q, k = mnf(p)
    print(f'{name}: {case(q)}:  {show((q[0][9:], q[1][9:]))}')
    for m in (1, 2):
        e, k2 = mnf(E(q, m))
        print(f'     E(.,{m}) after {k2} M, {case(e)}: {show((e[0][9:], e[1][9:]))}')
