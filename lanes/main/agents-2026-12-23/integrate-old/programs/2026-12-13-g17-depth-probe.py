"""Independent probe for G17, G18, G19 on blp.py.

Tests:
1. Exact raw E and M transitions for bodies containing `h; N{items}` (nodes hung under copy head h).
2. Sibling sequences under h: `h; N{c1}; N{c2}`, `h; N{leaf}; N`, `h; N{leaf}; N{leaf}`, etc.
3. Interaction with ordinary nodes after `h; N{...}`, copy heads after `h; N{...}`,
   multiple markers, and units.
4. Whether copy capture or ordinary-child interleaving ever resets depth or breaks validity/stability.
5. Exact M-normal forms and E-children of T_1, T_2, T_3, T_4 (whole-copy tapes) and intermediate prefixes.
"""
import sys
sys.path.insert(0, '/srv/vault/projects/logic-unity/tracks/A-reflection-algebra/code')
from blp import *

Z = ((0, 1, 2), (0, 1, 2, 3))
def mk(rows):
    return (Z + tuple(tuple(r) for r, _ in rows), (1, 1) + tuple(l for _, l in rows))

def mnf(p, cap=200):
    k = 0
    while case(p) == 'M' and k < cap:
        p = M(p)
        k += 1
    return p, k

def suffix_str(p, start=9):
    return show((p[0][start:], p[1][start:]))

def pair_rows(o1, o2, x):
    return [((o1, o2, x, x+1), 1), ((o1, o2, x, x+1, x+2), 2), ((x, x+1, x+2, x+3), 1)]

C1 = [((0,1,2,3,4),2), ((0,1,2,3,4,5),3)] + pair_rows(3, 4, 5)
U = [((3,4,8,9),1), ((3,4,8,9,10),2)]
H10 = [((3,4,8,9,10,11),3)]

def nd(p, j):
    return [((0,1,2,p,j,j+1),3)]

def head(j):
    return [((3,4,8,9,j,j+1),3)]

print("=== SECTION 1: Siblings under h and exact depth recursion ===")
cases_s1 = [
    ("h; N",                      C1 + U + H10 + nd(10,11)),
    ("h; N; N",                   C1 + U + H10 + nd(10,11) + nd(10,12)),
    ("h; N; N; N",                C1 + U + H10 + nd(10,11) + nd(10,12) + nd(10,13)),
    ("h; N{leaf}",                C1 + U + H10 + nd(10,11) + nd(11,12)),
    ("h; N{leaf}; N",             C1 + U + H10 + nd(10,11) + nd(11,12) + nd(10,13)),
    ("h; N{leaf}; N; N",          C1 + U + H10 + nd(10,11) + nd(11,12) + nd(10,13) + nd(10,14)),
    ("h; N{leaf}; N{leaf}",       C1 + U + H10 + nd(10,11) + nd(11,12) + nd(10,13) + nd(13,14)),
    ("h; N{leaf}; N{leaf}; N",    C1 + U + H10 + nd(10,11) + nd(11,12) + nd(10,13) + nd(13,14) + nd(10,15)),
    ("h; N; N{leaf}",             C1 + U + H10 + nd(10,11) + nd(10,12) + nd(12,13)),
    ("h; N{leaf,leaf}",           C1 + U + H10 + nd(10,11) + nd(11,12) + nd(11,13)),
    ("h; N{node{leaf}}",          C1 + U + H10 + nd(10,11) + nd(11,12) + nd(12,13)),
    ("h; N{node{leaf}}; N",       C1 + U + H10 + nd(10,11) + nd(11,12) + nd(12,13) + nd(10,14)),
    ("h; N{node{leaf}}; N{leaf}", C1 + U + H10 + nd(10,11) + nd(11,12) + nd(12,13) + nd(10,14) + nd(14,15)),
]

for name, rows in cases_s1:
    p = mk(rows)
    assert is_blp(p), f"Invalid: {name}"
    print(f"\n[{name}] case={case(p)}")
    if case(p) == 'limit':
        for m in (1, 2):
            e = E(p, m)
            print(f"  E(.,{m}) RAW ({case(e)}): {suffix_str(e)}")

print("\n=== SECTION 2: Interaction with preceding body b (ordinary children / copy heads) ===")
# What if b already has an ordinary child node(9->10), THEN h(11); N(11->12)?
# Wait: in a body with mark at row 9, ordinary node under mark is nd(9, 10).
# Then copy head is head(11) = (3,4,8,9,11,12)/3.
# Then node under h is nd(11, 12).
cases_s2 = [
    ("node(9,10); h(11); N(11,12)",
     C1 + U + nd(9,10) + head(11) + nd(11,12)),
    ("node(9,10); h(11); N(11,12); N(11,13)",
     C1 + U + nd(9,10) + head(11) + nd(11,12) + nd(11,13)),
    ("h(10); N(10,11); node(9,12)",
     C1 + U + H10 + nd(10,11) + nd(9,12)),
    ("h(10); N(10,11); node(9,12); h(13)",
     C1 + U + H10 + nd(10,11) + nd(9,12) + head(13)),
    ("h(10); N(10,11); node(9,12); h(13); N(13,14)",
     C1 + U + H10 + nd(10,11) + nd(9,12) + head(13) + nd(13,14)),
    ("h(10); N(10,11); h(12)",
     C1 + U + H10 + nd(10,11) + head(12)),
    ("h(10); N(10,11); h(12); N(12,13)",
     C1 + U + H10 + nd(10,11) + head(12) + nd(12,13)),
    ("h(10); N(10,11); h(12); h(13); N(13,14)",
     C1 + U + H10 + nd(10,11) + head(12) + head(13) + nd(13,14)),
    ("h(10); N(10,11); node(9,12){leaf}",
     C1 + U + H10 + nd(10,11) + nd(9,12) + nd(12,13)),
    ("h(10); N(10,11); h(12); N(12,13); N(12,14)",
     C1 + U + H10 + nd(10,11) + head(12) + nd(12,13) + nd(12,14)),
]

for name, rows in cases_s2:
    p = mk(rows)
    assert is_blp(p), f"Invalid: {name}"
    c = case(p)
    print(f"\n[{name}] case={c}")
    if c == 'limit':
        for m in (1, 2):
            e = E(p, m)
            print(f"  E(.,{m}) RAW ({case(e)}): {suffix_str(e)}")
    elif c == 'M':
        q = M(p)
        print(f"  M^1 ({case(q)}): {suffix_str(q)}")
        qnf, k = mnf(p)
        print(f"  M^{k} ({case(qnf)}): {suffix_str(qnf)}")

print("\n=== SECTION 3: Units, marks, copies, omega inside N (parent=10, idx=11) ===")
# Inside N(10->11), N is an ORDINARY OWNER with parent=10, idx=11!
# Test unit, mark, copy, and omega under (10, 11):
cases_s3 = [
    ("h; N{unit(nil, nil)}",
     C1 + U + H10 + nd(10,11) + [((10,11,12,13),1)]),
    ("h; N{unit(leaf, nil)}",
     C1 + U + H10 + nd(10,11) + nd(11,12) + [((10,11,13,14),1)]),
    ("h; N{unit(nil, mark(nil, nil))}",
     C1 + U + H10 + nd(10,11) + [((10,11,12,13),1), ((10,11,12,13,14),2)]),
    ("h; N{unit(nil, mark(nil, copy(nil)))}",
     C1 + U + H10 + nd(10,11) + [((10,11,12,13),1), ((10,11,12,13,14),2), ((10,11,12,13,14,15),3)]),
    ("h; N{omega}",
     C1 + U + H10 + nd(10,11) + pair_rows(10, 11, 12)),
    ("h; N{leaf}; N{unit(nil, nil)}",
     C1 + U + H10 + nd(10,11) + nd(11,12) + nd(10,13) + [((10,13,14,15),1)]),
    ("h; N{omega}; N",
     C1 + U + H10 + nd(10,11) + pair_rows(10, 11, 12) + nd(10,15)),
]

for name, rows in cases_s3:
    p = mk(rows)
    assert is_blp(p), f"Invalid: {name}"
    c = case(p)
    print(f"\n[{name}] case={c}")
    if c == 'limit':
        for m in (1, 2):
            e = E(p, m)
            print(f"  E(.,{m}) RAW ({case(e)}): {suffix_str(e)}")
    elif c == 'M':
        q = M(p)
        print(f"  M^1 ({case(q)}): {suffix_str(q)}")
        qnf, k = mnf(p)
        print(f"  M^{k} ({case(qnf)}): {suffix_str(qnf)}")

print("\n=== SECTION 4: Check markLeaf over (h; N) and (h; N{leaf}) ===")
# In a forest under U=(3,4,8,9)/1, mark at 9:
# mark nil (node (h; N) nil) -> E(., m) should repeat mark!
# WAIT: check what (mark nil (node (h; N) nil)) is:
p_m1 = mk(C1 + U + H10 + nd(10,11) + nd(9,12))
print("\n[mark nil (node (h; N) nil)] case=", case(p_m1))
for m in (1, 2):
    e = E(p_m1, m)
    print(f"  E(.,{m}) RAW ({case(e)}): {suffix_str(e, 8)}")

# What about unit omega (node (mark nil (h; N)) nil)? i.e. unitLeaf over mark(h;N)!
# Wait: mark is at 9, h is at 10, N is at 11, then node under unit (parent=8) is nd(8, 12)!
p_u1 = mk(C1 + U + H10 + nd(10,11) + nd(8,12))
print("\n[unit omega (node (mark nil (h; N)) nil)] valid=", is_blp(p_u1), "case=", case(p_u1))
for m in (1, 2):
    e = E(p_u1, m)
    print(f"  E(.,{m}) RAW ({case(e)}): {suffix_str(e, 7)}")
