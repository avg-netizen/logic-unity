"""Independent raw addresses, scoped terms and Qi's actual M/E for LU-A-Q14."""
from collections import Counter
import json
from pathlib import Path
import sys

sys.path.insert(0, 'tracks/A-reflection-algebra/code')
sys.path.insert(0, 'lanes/astra/A-pending')
import blp
import level4
from scoped_terms import Node, rows_of, step, term_of

HERE = Path(__file__).resolve().parent
N, K, T = Node('N'), Node('K'), Node('T')


def placed(forest, owner=()):
    return (Node('N', (Node('N', owner + (Node('C', forest),)),)),)


def high(e):
    return Node('T', (K,) + (N,) * e)


def direct(es, x, close):
    seq = [('N', 0), ('N', 3), ('C', 3, 4)]
    for e in es:
        i = 3 + len(seq)
        seq += [('T', 3, 4, 5), ('K', 3, 4, 5, i)] + [('N', i)] * e
    seq += [('T', 3, 4, 5)] * x
    if close:
        seq.append(('N', 5))
    return tuple(seq)


def as_raw(tree):
    seq = rows_of(tree)
    raw = level4.to_blp(seq)
    assert blp.is_blp(raw) and level4.from_blp(raw) == seq and term_of(seq) == tree
    return raw


def compare(tree, expected, tag, m, counts):
    raw = as_raw(tree)
    assert step(tree, m) == (tag, expected)
    assert blp.case(raw) == tag
    got = blp.E(raw, m) if tag == 'limit' else blp.M(raw)
    assert got == as_raw(expected)
    counts['E' if tag == 'limit' else 'M'] += 1
    counts['largest_output'] = max(counts['largest_output'], blp.length(got))


def repeated_units(forest, m):
    return (Node('N', (Node('N', (Node('C', forest),) * (2**m)),)),)


def main():
    data = json.loads((HERE / 'oracle.json').read_text())
    census = json.loads(Path('tracks/A-reflection-algebra/results/poral_census6.json').read_text())
    census_at = {(r['pattern'], r['value']) for r in census['census']}
    counts, samples = Counter(), []
    for row in data['rows']:
        es, x = row['es'], row['x']
        close = es[-1] == 0 or x > 0
        forest = tuple(high(e) for e in es) + (T,) * x
        tree = placed(forest + ((N,) if close else ()))
        literal = level4.to_blp(direct(es, x, close))
        assert literal == as_raw(tree)
        assert row['normalized'] == row['body']
        for m in range(5):
            if close:
                child = repeated_units(forest, m)
            else:
                child = placed(forest[:-1] + (high(es[-1]-1),) * (2**m))
            compare(tree, child, 'limit', m, counts)
        counts['translated'] += 1
        if (es, x) in [([1], 0), ([2], 0), ([1, 0], 0), ([1], 1), ([2, 1, 0], 1)]:
            samples.append({'es': es, 'x': x, 'display': row['value'], 'body': row['body'],
                            'exact_census_witness': (row['body'], row['value']) in census_at,
                            'input': blp.show(literal), 'E1': blp.show(blp.E(literal, 1))})
    for row in data['secondTails']:
        q, x = row['q'], row['x']
        forest = (Node('T', (K, K)),) + (high(0),) * q + (T,) * x
        tree = placed(forest + (N,))
        for m in range(5):
            compare(tree, repeated_units(forest, m), 'limit', m, counts)
        if (q, x) in [(0, 0), (1, 0)]:
            samples.append({'second_gadget': row, 'input': blp.show(as_raw(tree)),
                            'E1': blp.show(blp.E(as_raw(tree), 1))})
        counts['translated'] += 1
    checks = Counter()
    # Local K materializes the actual owner, with arbitrary ordinary siblings
    # before the K. A leaf of K repeats K and its remaining children instead.
    owners = [(), (N,), (N, N), (Node('N', (N, N)),), (Node('C', (T,)),), (Node('C', (high(2),)),)]
    for owner in owners:
        for e in range(5):
            for prior in [(), (T,), (high(1), high(0))]:
                before = (N,) * e
                source = placed(prior + (Node('T', before + (K,)),), owner)
                result = placed(prior + (Node('T', before + (Node('N', owner),)),), owner)
                compare(source, result, 'M', 0, checks)
                for m in range(5):
                    trunk = Node('K', (N,) * e)
                    whole = Node('K', (N,) * (e+1))
                    source = placed(prior + (Node('T', (whole,)),), owner)
                    result = placed(prior + (Node('T', (trunk,) * (2**m)),), owner)
                    compare(source, result, 'limit', m, checks)
    print(json.dumps({'first_step_on_translations': counts, 'placement_controls': checks,
                      'm_range': [0, 4], 'samples': samples}, indent=1, ensure_ascii=False))


if __name__ == '__main__':
    main()
