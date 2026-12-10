"""Bounded literal comparison for both moves in the BO first sequence."""
import json
import sys

sys.path.insert(0, 'tracks/A-reflection-algebra/code')
sys.path.insert(0, 'lanes/astra/A-pending')
import blp


def pattern(entries):
    return tuple(r for r, _ in entries), tuple(s for _, s in entries)


def run():
    prefix = list(zip(*blp.P_BO))[:4]
    pairs = []
    children = {}
    largest = 0
    for n in range(32):
        y = 5 + 2 * n
        before = prefix + pairs
        root = ((0, 1, 2, y, y+1), 2)
        request = ((2, y, y+1, y+2), 1)
        raw = pattern(before + [root, request])
        anchor = before + [root, ((0, 1, 2, y, y+1, y+2), 3)]
        first = pattern(anchor + [((0, 1, 2, y, y+1, y+2, y+3), 3)])
        copied = [(tuple(y + x for x in row), step) for row, step in before[2:]]
        second = pattern(anchor + [((y, y+1, y+2, y+3), 1)] + copied)
        assert blp.case(raw) == 'M' and blp.M(raw) == first
        assert blp.case(first) == 'M' and blp.M(first) == second
        largest = max(largest, blp.length(second))
        if (n+1).bit_count() == 1:
            m = (n+1).bit_length()-1
            assert blp.E(blp.P_BO, m) == raw
            children[m] = blp.length(raw)
        pairs.extend((root, request))
    return dict(pair_counts=[1, 32], checked_M_equalities=64,
                bo_E_child_lengths=children, largest_M2_rows=largest)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
