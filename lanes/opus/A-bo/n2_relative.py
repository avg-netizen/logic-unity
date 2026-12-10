"""n = 2 uncut BO pattern: compare its descent tree with the n = 1 descent tree under the
relative relocation  R : rows of L1 from row 7 on  ->  rows of L2 from row 14 on,
  entry x >= 3 -> x + 7;  entries 0,1,2 -> 7,8,9 in every row except the current last row,
  where they stay 0,1,2.
Rows 1..13 of L2 are kept.  Exhaustive over all E(m)-paths (m in 1..M) up to depth D, with
M-moves run to the next non-M case and successor rows deleted.  Reports the first divergence.
Run from ROOT:  python3 -B lanes/opus/A-bo/n2_relative.py [D] [M]
"""
import itertools, json, sys
sys.path.insert(0, 'tracks/A-reflection-algebra/code')
sys.path.insert(0, 'lanes/astra/A-twomarkers')
import blp
from uncut_pairs import paired


def run(p, lim=200):
    k = 0
    while blp.case(p) == 'M':
        p = blp.M(p); k += 1
        assert k < lim
    return p


def step(p, m):
    c = blp.case(p)
    if c == 'successor':
        return run(blp.delete(p))
    if c == 'limit':
        return run(blp.E(p, m))
    return None


def R(p1, head2):
    rows, steps = p1
    out = []
    for i, r in enumerate(rows[6:]):
        last = (i == len(rows) - 7)
        out.append(tuple((x if last else x + 7) if x < 3 else x + 7 for x in r))
    return head2[0] + tuple(out), head2[1] + steps[6:]


def main(D=6, Mx=3):
    L1, L2 = run(paired(1)), run(paired(2))
    head2 = (L2[0][:13], L2[1][:13])
    assert R(L1, head2) == L2
    checked, diverge = 0, []
    frontier = [((), L1, L2)]
    for d in range(D):
        nxt = []
        for path, p1, p2 in frontier:
            for m in range(1, Mx + 1):
                q1, q2 = step(p1, m), step(p2, m)
                if q1 is None or q2 is None:
                    continue
                checked += 1
                if R(q1, head2) != q2:
                    diverge.append({'path': path + (m,), 'n1': blp.show(q1), 'n2': blp.show(q2),
                                    'n1_case': blp.case(q1), 'n2_case': blp.case(q2)})
                    continue
                nxt.append((path + (m,), q1, q2))
                if blp.case(q1) == 'successor':
                    break
        frontier = nxt
    return {'depth': D, 'max_m': Mx, 'pairs_checked': checked, 'divergences': len(diverge),
            'first_divergences': diverge[:3]}


if __name__ == '__main__':
    a = [int(x) for x in sys.argv[1:]]
    print(json.dumps(main(*a), indent=1))
