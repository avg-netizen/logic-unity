"""A short occurrence of a nonempty insertion. Run from the repository root."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tracks/A-reflection-algebra/code"))
import blp


def bare(n):
    rows, steps = blp.ZERO
    for i in range(3, 3 + 2 * n, 2):
        rows += ((0, 1, 2, i, i + 1), (2, i, i + 1, i + 2))
        steps += (2, 1)
    return rows, steps


def follow(p, ops):
    for op in ops.split():
        if op == "M":
            assert blp.case(p) == "M"
            p = blp.M(p)
        elif op == "E":
            assert blp.case(p) == "limit"
            p = blp.E(p, 1)
        elif op == "pre":
            assert blp.length(p) > 2
            p = blp.delete(p)  # prefix passage, independent of raw case
        else:
            raise ValueError(op)
        assert blp.is_blp(p)
    return p


# F at m=1 gives four pairs. The placed third root yields a repeated
# second history. Inside its second copy expose the first pair's node.
floor = blp.parse([0, 1, 2, -1, 0, 1, 2, 3, -1, 0, 1, 2, 3, 4, -2,
                   2, 3, 4, 5, -1, 0, 1, 2, 3, 5, 6, -3])
assert blp.E(floor, 2) == bare(4)
w6 = follow(bare(4), "M M pre M E pre pre M pre")
assert w6[0][-1] == (9, 10, 16, 17, 18, 19)
print("W6", blp.show(w6))
out = follow(w6, "M")
print("output", blp.show(out))
# The prefix through the first pair of the reattached block is enough.
twice = follow(out, "pre pre pre pre M E E")
mixed = follow(twice, "pre")
plain = follow(out, "pre pre pre pre pre E")
assert mixed[0][16:] == ((9, 10, 16, 17, 18), (0, 1, 2, 17, 18, 19),
                         (9, 10, 16, 19, 20))
assert plain[0][16:] == ((9, 10, 16, 17, 18), (9, 10, 16, 18, 19))
for name, p in [("plain", plain), ("mixed", mixed)]:
    print(name, blp.show((p[0][16:], p[1][16:])))
