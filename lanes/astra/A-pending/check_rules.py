"""Check syntactic equality including steps; the candidate and oracle use different operations."""
import argparse
from collections import Counter
import json
import sys

sys.path.insert(0, 'tracks/A-reflection-algebra/code')
import blp as B
import level4 as L
import level5_terms as U
from scoped_terms import Node, rows_of, sequences, step, term_of


def compare(s, mmax):
    p = L.to_blp(s)
    t = term_of(s)
    assert rows_of(t) == s and B.is_blp(p)
    case = B.case(p)
    out = []
    for m in range(mmax + 1 if case == 'limit' else 1):
        tag, term = step(t, m)
        oracle = B.E(p, m) if case == 'limit' else B.M(p) if case == 'M' else B.delete(p)
        encoded = rows_of(term)
        assert tag == case and L.to_blp(encoded) == oracle, (s, case, m, encoded, oracle)
        assert term_of(encoded) == term
        out.append(encoded)
    return case, out


def named():
    def info(p):
        rows, steps = p
        for i in range(3, len(rows) + 1):
            seq = L.from_blp((rows[:i], steps[:i]))
            if seq is None or term_of(seq) is None:
                return {'first_rejected_row': i, 'entries': rows[i-1], 'step': steps[i-1]}
        return {'in_class': True}
    result = {}
    for name, p in [('BO', B.P_BO), ('INIT', B.P_INIT)]:
        trace = []
        for _ in range(7):
            c = B.case(p)
            trace.append({'length': B.length(p), 'case': c, **info(p)})
            if c != 'M':
                break
            p = B.M(p)
        result[name] = trace
    return result


def run(bound, mmax, deep, lo=0):
    counts, depth2 = Counter(), Counter()
    outer = 0
    for s in sequences(bound):
        if len(s) < lo or not any(row[0] == 'K' for row in s):
            continue
        case, outputs = compare(s, mmax)
        u5 = U.term_of(s) is not None
        counts[('U5' if u5 else 'outside U5') + ' ' + case] += 1
        def nonlocal_ref(n):
            return n.depth > 0 or any(nonlocal_ref(k) for k in n.kids)
        outer += any(nonlocal_ref(n) for n in term_of(s))
        if len(s) <= deep:
            for q in outputs:
                tag, _ = compare(q, mmax)
                depth2[tag] += 1
    return {'lower_bound': lo, 'upper_bound': bound, 'mmax': mmax,
            'first_step_inputs': counts, 'inputs_with_outer_reference': outer,
            'second_step_input_bound_on_parent': deep, 'second_steps_with_multiplicity': depth2,
            'named': named()}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--bound', type=int, default=9)
    parser.add_argument('--lo', type=int, default=0)
    parser.add_argument('--mmax', type=int, default=2)
    parser.add_argument('--deep', type=int, default=7)
    print(json.dumps(run(**vars(parser.parse_args())), indent=2))
