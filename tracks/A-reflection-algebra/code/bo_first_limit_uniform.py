"""Exact literal-operation controls for A-R49, only n=9 and n=16.

From the repository root:
  python tracks/A-reflection-algebra/code/bo_first_limit_uniform.py

The actual traces use blp.py's literal case/M operations. The recursive L
constructor is used only afterward for comparison with each final pattern.
"""

import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import blp


def paired(n):
    rows, steps = (part[:4] for part in blp.P_BO)
    tail = tuple(row for i in range(5, 5 + 2*n, 2)
                 for row in ((0, 1, 2, i, i+1), (2, i, i+1, i+2)))
    return rows + tail, steps + (2, 1)*n


def cat(*patterns):
    return (tuple(x for p in patterns for x in p[0]),
            tuple(x for p in patterns for x in p[1]))


def recursive_limit(n):
    p = blp.blp((0, 1, 2), 1, (0, 1, 2, 3), 1, (0, 1, 2, 3, 4), 2,
                (0, 1, 2, 3, 4, 5), 2, (0, 1, 2, 5, 6), 2,
                (0, 1, 2, 5, 6, 7), 3, (5, 6, 7, 8), 1,
                (5, 6, 7, 8, 9), 2, (5, 6, 7, 8, 9, 10), 3,
                (0, 1, 2, 9, 10, 11), 3)
    for k in range(1, n):
        c = 2*k+5
        header = cat(paired(k), blp.blp((0, 1, 2, c, c+1), 2,
                                       (0, 1, 2, c, c+1, c+2), 3))
        tail_rows = p[0][1:]
        translated = tuple(
            tuple(x if i == len(tail_rows)-1 and x < 3 else x+c for x in row)
            for i, row in enumerate(tail_rows))
        p = cat(header, (translated, p[1][1:]))
    return p


def run_checks():
    results = []
    for n in (9, 16):
        p = paired(n)
        starts = []
        for j in range(3*n+4):
            assert blp.case(p) == 'M', (n, j, 'early non-transient')
            row, step = p[0][-1], p[1][-1]
            starts.append(row[-step-2])
            assert starts[-1] >= 2, (n, j, starts[-1])
            p = blp.M(p)
            assert blp.is_blp(p), (n, j, 'invalid output')
        a = n*(n+4)
        assert blp.case(p) == 'limit'
        assert p == recursive_limit(n)
        assert len(p[0]) == a+5
        assert p[0][-2:] == (tuple(range(a, a+6)), (0, 1, 2, a+4, a+5, a+6))
        assert p[1][-2:] == (3, 3)
        encoded = json.dumps(p, separators=(',', ':')).encode()
        results.append({
            'n': n,
            'first_limit_steps': 3*n+4,
            'length': len(p[0]),
            'copy_start_min': min(starts),
            'copy_start_max': max(starts),
            'all_preterminal_cases_transient': True,
            'all_copy_starts_at_least_two': True,
            'all_outputs_valid_blp': True,
            'final_case': 'limit',
            'equals_recursive_L_n': True,
            'length_formula': True,
            'last_two_rows_formula': True,
            'final_pattern_sha256': hashlib.sha256(encoded).hexdigest(),
        })
    return {
        'date': '2026-12-10',
        'note': 'A-R49',
        'grade': 'EXECUTED exact integer checks, not a Lean receipt',
        'literal_engine': 'tracks/A-reflection-algebra/code/blp.py: case, M, is_blp',
        'method': ('Apply only literal M operations to paired(n); compare afterward '
                   'with a separate recursive L constructor. No recurrence is used '
                   'to compute the actual trace.'),
        'cases': results,
    }


if __name__ == '__main__':
    print(json.dumps(run_checks(), indent=2))
