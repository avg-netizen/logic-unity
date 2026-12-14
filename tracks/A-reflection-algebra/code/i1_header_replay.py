"""A-R975. Bounded G13/G14 checks against literal blp operations.

m=0 is a diagnostic. Only positive expansion indices enter the rank.
The number of visible limit rows is a syntactic count, not a D-depth.
"""
from blp import E, M, case, is_blp, length
from i1_inner_block_compare import B, child_block, compact2, mnf


def rows(p):
    return list(zip(*p, strict=True))


def tape(rs):
    return tuple(zip(*rs, strict=True))


def replay(prefix, m, expected):
    j = len(prefix) + 1
    p = tape(prefix + [((3, 4, 5, j, j + 1), 2)])
    assert is_blp(p) and case(p) == "M"
    q = M(p)
    assert rows(q) == prefix + [((0, 1, 2, 5, j, j + 1), 3)]
    assert case(q) == "limit"
    child = E(q, m)
    donor = prefix[4:]
    copies = []
    for n in range(2**m):
        shift = n * len(donor)
        copies.extend((tuple(x if x < 5 else x + shift for x in r), step)
                      for r, step in donor)
    assert rows(child) == prefix[:4] + copies
    normal, calls = mnf(child)
    assert is_blp(normal) and case(normal) == "limit"
    indices = [i for i, (r, step) in enumerate(rows(normal), 1)
               if r[:3] == (0, 1, 2) and len(r) == 6 and step == 3]
    assert (length(child), calls, length(normal)) == expected
    print(j, m, len(donor), *expected, indices)
    return normal


def main():
    p = compact2
    for _ in range(6):
        assert case(p) == "M"
        p = M(p)
    inner = [((3, 4, 5) + r[3:] if r[:3] == (0, 1, 2) else r, step)
             for r, step in child_block(8)]
    assert rows(p) == rows(compact2)[:7] + inner
    assert case(p) == "M" and M(p) == B and case(B) == "limit"
    print("compact 2 matches the recoloured child block after six M calls")
    print("header m donor_rows child_rows M_calls normal_rows limit_indices")
    for m, triple in enumerate([(7, 4, 8), (10, 8, 15), (16, 16, 38), (28, 32, 120)]):
        replay(rows(B)[:7], m, triple)
    p10 = replay(rows(B)[:9], 1, (14, 2, 19))
    replay(rows(B)[:9], 2, (24, 4, 54))
    replay(rows(B)[:12], 1, (20, 4, 28))
    inner_header = tape(rows(p10)[:18])
    assert rows(inner_header)[-1] == ((13, 14, 15, 18, 19), 2)
    assert case(inner_header) == "M"
    assert rows(M(inner_header)) == rows(p10)[:17] + [((0, 1, 2, 15, 18, 19), 3)]
    print("P10 inner header opens pointer 15")
    three = tape(rows(compact2) + [((3, 4, 5, 10, 11), 2), ((5, 10, 11, 12), 1)])
    q, n = mnf(three)
    assert (n, length(q), case(q)) == (10, 20, "limit")
    print("compact 3 reaches a 20-row limit after ten M calls")


if __name__ == "__main__":
    main()
