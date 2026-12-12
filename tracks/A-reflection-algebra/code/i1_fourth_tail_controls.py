"""Finite controls for the two next-E cases; not a rank or universal test."""
import blp
from i1_wide_three_row_controls import SEED


def transient(p):
    moves = 0
    while (case := blp.case(p)) in ("M", "del"):
        assert moves < 1000 and len(p[0]) < 300_000
        p = blp.M(p) if case == "M" else blp.delete(p)
        moves += 1
    return p, moves


def expand(p, choice=0):
    assert blp.case(p) == "limit"
    return blp.E(p, choice + 1)


def fourth(m, l, last):
    p, _ = transient(expand(SEED, m))
    p = expand(p, l)
    for i in range(2 ** (l + 1)):
        p, _ = transient(expand(p, last if i + 1 == 2 ** (l + 1) else 0))
    for _ in range(2):  # First X opening and one remaining X.
        p, steps = transient(expand(p))
        assert steps == 1
    p, steps = transient(expand(p))
    assert steps == 7 * 2**m + 2
    for _ in range(2):  # Once-translated opening and its remaining X.
        p, steps = transient(expand(p))
        assert steps == 2
    return p


def main():
    checked = 0
    for m in range(3):
        for l in range(2):
            for last in range(3):
                p = fourth(m, l, last)
                new = expand(p)
                if last == 0:
                    assert blp.case(new) == "limit"
                    child = new[0][-1]
                    assert child[:3] == (0, 1, 2) and child[-3] > p[0][-1][-3]
                else:
                    assert blp.case(new) == "M"
                    final, steps = transient(new)
                    assert blp.case(final) == "limit" and steps == 7 * 2**m + 4
                checked += 1
    print(f"{checked} fourth-cold controls passed")


if __name__ == "__main__":
    main()
