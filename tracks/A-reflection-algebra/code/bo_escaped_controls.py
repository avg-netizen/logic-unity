"""Literal BO escape controls. These finite checks are not a rank proof.

Run from the repository root:
    python tracks/A-reflection-algebra/code/bo_escaped_controls.py
"""
import blp
from bo_first_limit_uniform import recursive_limit


def normalize(pattern, count):
    for _ in range(count):
        assert blp.case(pattern) == "M"
        pattern = blp.M(pattern)
    assert blp.case(pattern) == "limit"
    return pattern


def boundary(n, first, path):
    pattern = normalize(blp.E(recursive_limit(n), first), n)
    for index in path:
        pattern = normalize(blp.E(pattern, index), n)
    return pattern


def shifted_blocks(pattern, cut, count):
    rows, steps = blp.delete(pattern)
    block = rows[cut - 1:]
    suffix = tuple(tuple(x + i * len(block) if x >= cut else x for x in row)
                   for i in range(count) for row in block)
    return rows[:cut - 1] + suffix, steps[:cut - 1] + steps[cut - 1:] * count


def run():
    tests = 0
    for n in (1, 2, 3, 5):
        for first, widen in ((1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)):
            width = 2 ** first
            paths = {(1,) * width, (widen,) + (1,) * (width - 1),
                     (1,) * (width - 1) + (widen,)}
            for path in sorted(paths):
                pattern = boundary(n, first, path)
                cut = n * (n + 4) + 2
                assert pattern[0][-1][-3] == cut
                block_size = len(pattern[0]) - cut
                for index in (1, 2, 3, 4):
                    count = 2 ** index
                    child = blp.E(pattern, index)
                    control = n, first, path, index
                    assert child == shifted_blocks(pattern, cut, count), control
                    for i in range(count - 1 + n):
                        assert blp.case(child) == "M", (control, i)
                        old_length = len(child[0])
                        child = blp.M(child)
                        growth = block_size * max(count - 1 - i, 0)
                        assert len(child[0]) == old_length + growth, (control, i)
                    assert blp.case(child) == "limit" and blp.is_blp(child), control
                    tests += 1
    return tests


if __name__ == "__main__":
    print(f"{run()} exact finite controls passed")
