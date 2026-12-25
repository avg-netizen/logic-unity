"""Independent blp.py verification script for G22 and G23.

Part 1 (G22b): Verify tape nil n == (root (oms n)).rows for n = 1..4 and M-normal forms.
Part 2 (G22b): Verify DeepItemsPair.four_moves on 7 novel complex Items terms under
               both owner(3,4) and deeper owner(4,7) (14 cases total).
Part 3 (G23b/c): Probe tape(i, n) for i = leaf, leaf;leaf, omega, and flatTerm 1
                 to determine the exact structural recursion of gain 2.
"""
import sys
sys.path.insert(0, '/srv/vault/projects/logic-unity/tracks/A-reflection-algebra/code')
from blp import *

Z = ((0, 1, 2), (0, 1, 2, 3))
def mk(rows): return (Z + tuple(tuple(r) for r, _ in rows), (1, 1) + tuple(l for _, l in rows))
def mnf(p, cap=400):
    k = 0
    while case(p) == 'M' and k < cap:
        p = M(p)
        k += 1
    return p, k
def show_from(p, k): return show((p[0][k:], p[1][k:]))

def nodeRow(p, j):
    return ((0,1,2,j,j+1), 2) if p == 0 else ((0,1,2,p,j,j+1), 3)
def tag_row(tag, e, j):
    p, q, r, s = e
    if tag == 'node': return nodeRow(p, j)
    if tag == 'unit': return ((q, p, j, j+1), 1)
    if tag == 'mark': return ((r, q, p, j, j+1), 2)
    if tag == 'copy': return ((s, r, q, p, j, j+1), 3)
def tag_down(tag, e, j):
    p, q, r, s = e
    if tag == 'node': return (j, p, 0, 0)
    if tag == 'unit': return (j, p, q, 0)
    return (j, p, q, r)

def emit_term(t, e, start):
    kind = t[0]
    if kind == 'nil': return []
    if kind in ('node', 'unit', 'mark', 'copy'):
        _, left, right = t
        w1 = emit_term(left, e, start)
        j = start + len(w1)
        return w1 + [tag_row(kind, e, j)] + emit_term(right, tag_down(kind, e, j), j+1)
    if kind == 'omega':
        j = start
        e1 = tag_down('unit', e, j)
        e2 = tag_down('mark', e1, j+1)
        return [tag_row('unit', e, j), tag_row('mark', e1, j+1), tag_row('unit', e2, j+2)]
    if kind == 'om':
        _, i = t
        w1 = emit_term(i, e, start)
        return w1 + emit_term(('omega',), e, start + len(w1))
    raise ValueError(kind)

NIL = ('nil',)
LEAF = ('node', NIL, NIL)
def ND(i, k): return ('node', i, k)
def UN(i, l): return ('unit', i, l)
def MK(l, b): return ('mark', l, b)
def CP(b, k): return ('copy', b, k)
def OM(i): return ('om', i)
OMEGA = ('omega',)

stem4 = [((0,1,2,3,4), 2), ((0,1,2,3,4,5), 3)]
pair5 = [((3,4,5,6),1), ((3,4,5,6,7),2), ((5,6,7,8),1)]

print('=== PART 1 (G22b): tape nil n vs (root (oms n)).rows for n = 1..4 ===')
oms = NIL
for n in range(1, 5):
    oms = OM(oms)
    term_rows = emit_term(ND(NIL, ND(NIL, oms)), (0,0,0,0), 3)
    tape_rows = list(stem4)
    for k in range(n):
        a = 5 + 3*k
        tape_rows += [((3,4,a,a+1),1), ((3,4,a,a+1,a+2),2), ((a,a+1,a+2,a+3),1)]
    assert term_rows == tape_rows, f'Row mismatch at n={n}'
    p = mk(tape_rows)
    assert is_blp(p)
    q, k = mnf(p)
    print(f'n={n}: exact_match=True, valid=True, len={length(p)}, M^{k} -> {case(q)}, nf_len={length(q)}')

print('\n=== PART 2 (G22b): four_moves on 7 novel complex Items under owner(3,4) and owner(4,7) ===')
novel_items = [
    ('unit(leaf, mark(leaf, copy(node(nil,leaf), node(nil,leaf))))',
     UN(LEAF, MK(LEAF, CP(ND(NIL, LEAF), ND(NIL, LEAF))))),
    ('node(om(nil), unit(om(nil), mark(nil, copy(nil, node(nil, leaf)))))',
     ND(OM(NIL), UN(OM(NIL), MK(NIL, CP(NIL, ND(NIL, LEAF)))))),
    ('unit(nil, mark(nil, copy(nil, node(node(nil,nil), nil))))',
     UN(NIL, MK(NIL, CP(NIL, ND(LEAF, NIL))))),
    ('node(node(nil, om(nil)), leaf)',
     ND(ND(NIL, OM(NIL)), LEAF)),
    ('om(unit(nil, mark(nil, copy(copy(nil,nil),nil))))',
     OM(UN(NIL, MK(NIL, CP(CP(NIL, NIL), NIL))))),
    ('node(leaf, unit(omega, mark(leaf, copy(nil, node(nil, omega)))))',
     ND(LEAF, UN(OMEGA, MK(LEAF, CP(NIL, ND(NIL, OMEGA)))))),
    ('om(node(omega, leaf))',
     OM(ND(OMEGA, LEAF))),
]
for ctx_name, pre_rows, owner_e in [
    ('owner(3,4)', stem4, (4, 3, 0, 0)),
    ('owner(4,7)', stem4 + [nodeRow(4, 5), nodeRow(4, 6), nodeRow(4, 7)], (7, 4, 0, 0)),
]:
    start = 2 + len(pre_rows) + 1
    for name, it in novel_items:
        lhs = mk(pre_rows + emit_term(OM(it), owner_e, start))
        rhs = mk(pre_rows + emit_term(UN(it, MK(NIL, CP(NIL, ND(NIL, it)))), owner_e, start))
        assert is_blp(lhs) and is_blp(rhs)
        q = lhs
        for _ in range(4):
            assert case(q) == 'M'
            q = M(q)
        assert q == rhs
    print(f'{ctx_name}: ALL {len(novel_items)}/7 passed exact 4-step M check!')

print('\n=== PART 3 (G23b/c): tape(i, 2) for i = leaf, leaf;leaf, omega, and flatTerm 1 ===')
def sh_rows(rows, a, d):
    return [(tuple(x+d if x>=a else x for x in r), s) for r, s in rows]
def relabel(rows):
    return [(tuple(x+3 if x<3 else x for x in r), s) for r, s in rows]

# flatTerm 1 in AstraA3: node nil (node nil (unit nil (mark nil (copy nil nil))))
# Wait: check exact suffix of flatTerm 1 from block = M^7(compact 2):
compact2 = mk(stem4 + pair5 + [((3,4,5,8,9),2), ((5,8,9,10),1)])
block, k_b = mnf(compact2)
# rows 8..12 of block (0-indexed 7..11) are relabel(suffix(flatTerm 1)):
relabel_f1 = list(zip(block[0][7:12], block[1][7:12]))
body_f1 = pair5 + relabel_f1
print('body(flatTerm 1):', show((tuple(r for r,_ in body_f1), tuple(s for _,s in body_f1))))

t_f1_2 = mk(stem4 + body_f1 + sh_rows(body_f1, 5, len(body_f1)))
assert is_blp(t_f1_2)
print(f'tape(flatTerm 1, 2): raw_len={length(t_f1_2)}, case={case(t_f1_2)}')
q = t_f1_2
for step in range(1, 12):
    if case(q) != 'M': break
    q = M(q)
    print(f'  M^{step} ({case(q)}, len={length(q)}): tail={show_from(q, max(4, length(q)-12))}')
if case(q) == 'limit':
    for m in (1, 2):
        e = E(q, m)
        print(f'  E(NF, {m}) RAW ({case(e)}, len={length(e)}): tail={show_from(e, max(4, length(e)-12))}')

# Also check tape(flatTerm 1, 2) cut just before the copied children under the last node!
# Check what row 20 (the first copied node in M^1) is!
q1 = M(t_f1_2)
print('\nFull rows 12.. of M^1(tape(flatTerm 1, 2)):')
for idx in range(11, length(q1)):
    print(f'  {idx+1:2d}: {q1[0][idx]}/{q1[1][idx]}')
q2 = M(q1)
print('\nFull rows 12.. of M^2(tape(flatTerm 1, 2)):')
for idx in range(11, length(q2)):
    print(f'  {idx+1:2d}: {q2[0][idx]}/{q2[1][idx]}')
q3 = M(q2)
print('\nFull rows 12.. of M^3(tape(flatTerm 1, 2)):')
for idx in range(11, length(q3)):
    print(f'  {idx+1:2d}: {q3[0][idx]}/{q3[1][idx]}')
q4 = M(q3)
print('\nFull rows 12.. of M^4(tape(flatTerm 1, 2)):')
for idx in range(11, length(q4)):
    print(f'  {idx+1:2d}: {q4[0][idx]}/{q4[1][idx]}')
