"""Check the first limit on the uncut sequence of complete BO pairs."""
import json
import sys

sys.path.insert(0, 'tracks/A-reflection-algebra/code')
import blp


def paired(n):
    rows, steps = (part[:4] for part in blp.P_BO)
    tail = tuple(row for j in range(5, 5 + 2*n, 2)
                 for row in ((0, 1, 2, j, j + 1), (2, j, j + 1, j + 2)))
    return rows + tail, steps + (2, 1)*n


def main():
    moves = 0
    observations = []
    shifted_root = None
    for n in range(1, 33):
        p = paired(n)
        if (n & (n - 1)) == 0:
            assert p == blp.E(blp.P_BO, n.bit_length() - 1)
        for move in range(3*n + 4):
            if n == 2 and move == 2:
                shifted_root = p[0][11], p[1][11]
                assert shifted_root == ((7, 8, 9, 12, 13), 2)
            assert blp.case(p) == 'M'
            p = blp.M(p)
            moves += 1
        a = n*(n + 4)
        assert blp.case(p) == 'limit' and blp.length(p) == a + 5
        assert p[0][-2:] == (tuple(range(a, a + 6)), (0, 1, 2, a + 4, a + 5, a + 6))
        assert p[1][-2:] == (3, 3)
        observations.append({'pairs': n, 'moves': 3*n + 4, 'rows': len(p[0]), 'inner_anchor': a})
    return {'total_M': moves, 'shifted_root_in_second_pair': shifted_root, 'observations': observations}


if __name__ == '__main__':
    print(json.dumps(main(), indent=2))
