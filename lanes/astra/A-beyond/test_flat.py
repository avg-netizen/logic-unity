"""Read the fourth-copy M/E diagrams independently as operator iteration indices."""
import json
import sys

sys.path.insert(0, 'tracks/A-reflection-algebra/code')
sys.path.insert(0, 'lanes/astra/A-pending')
import blp
import level4
from scoped_terms import Node, rows_of, term_of

N = Node('N')
K = Node('K')


def pattern(owner, markers):
    unit = Node('C', tuple(markers))
    root = Node('N', (Node('N', (N,) * owner + (unit,)),))
    return level4.to_blp(rows_of((root,)))


def decode(raw):
    root, = term_of(level4.from_blp(raw))
    inner, = root.kids
    return inner.kids[:-1], inner.kids[-1].kids


def read_index(markers):
    """Exponent of the iteration of B_3, in Cantor form, for the observed shapes."""
    if len(markers) > 1:
        assert all(t == Node('T', (K,) * 3) for t in markers)
        return f'{len(markers)}'
    marker, = markers
    assert marker.head == 'T' and marker.kids[:3] == (K,) * 3
    ordinary = marker.kids[3:]
    assert ordinary and all(k.head == 'N' and k.kids == ordinary[0].kids for k in ordinary)
    assert all(n == N for n in ordinary[0].kids)
    degree = len(ordinary[0].kids)
    return f'w^(w^{degree}*{len(ordinary)})'


def run():
    data = []
    for s in (0, 1, 2, 3, 5):
        p = pattern(s, (Node('T', (K,) * 4),))
        assert blp.case(p) == 'M'
        q = blp.M(p)
        assert q == pattern(s, (Node('T', (K,) * 3 + (Node('N', (N,) * s),)),))
        owner, markers = decode(q)
        assert owner == (N,) * s
        assert read_index(markers) == f'w^(w^{s}*1)'
        assert blp.case(q) == 'limit'
        indices = []
        for m in range(5):
            child = blp.E(q, m)
            owner, markers = decode(child)
            assert owner == (N,) * s
            if s:
                expected = (Node('T', (K,) * 3 + (Node('N', (N,) * (s-1)),) * (2**m)),)
                index = f'w^(w^{s-1}*{2**m})'
            else:
                expected = (Node('T', (K,) * 3),) * (2**m)
                index = str(2**m)
            assert child == pattern(s, expected)
            # E(0) at zero gives one bare B_3 marker.
            got = '1' if markers == (Node('T', (K,) * 3),) else read_index(markers)
            assert got == index
            indices.append(index)
        data.append(dict(owner=s, m_image_rows=blp.length(q), children=indices))
    return data


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
