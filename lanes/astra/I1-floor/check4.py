"""Bounded two-pair gate test, using check.py's blp and pattern imports."""
from argparse import ArgumentParser
from collections import Counter, deque

from check import M, PATS, case, children, copied, length


START = PATS["pair"]
EXCEPTIONS = {START, M(START), M(M(START))}


def check(p):
    links, levels, aims = set(), {(0, 1, 2)}, set()
    for k, (r, s) in enumerate(zip(*p), 1):
        if k <= 2:
            continue
        if k == length(p) and p in EXCEPTIONS:
            break
        assert r[-2:] == (k, k + 1)
        assert (len(r), s) in ((4, 1), (5, 2), (6, 3), (7, 3), (8, 4))
        if len(r) == 4:
            if r[:2] not in links:
                prev = p[0][k - 2]
                assert len(prev) == 5 and r[:2] == (prev[2], k - 1)
                continue
            levels.add(r[:3])
        else:
            assert r[:3] in levels
        if len(r) in (6, 7):
            j = r[-3]
            if len(r) == 7:
                assert r[3:5] in links
            else:
                assert j in aims
            levels = {t for t in levels if t[2] < j}
            links = {t for t in links if t[1] < j}
            aims = {i for i in aims if i <= j}
            if len(r) == 7:
                continue
            links.add((j, k))
        if len(r) == 8:
            assert r[4:6] in links and r[3] in aims
            levels.add(r[4:7])
        aims.add(k)


def classify(p):
    r, s = p[0][-1], p[1][-1]
    c = case(p)
    extra = 0
    if c == "M":
        a, b = r[-s - 2:-s]
        span = p[0][a - 1:b - 1]
        names = r[:-s - 2]
        assert set(names) == {x for row in span for x in row if r[0] <= x < a}
        assert any(set(names) <= set(row) for row in span)
        assert 1 <= len(names) <= 2 or (p in EXCEPTIONS and names == (0, 1, 2))
        extra = length(M(p)) - length(copied(p))
        assert extra in (0, 1)
    return c, len(r), extra


def main(limit, prefixes, budget):
    seen = {START}
    todo = deque([START])
    counts = Counter()
    while todo and counts.total() < budget:
        p = todo.popleft()
        try:
            check(p)
            counts[classify(p)] += 1
        except AssertionError:
            print(p)
            raise
        more = children(p, (1, 2))
        if prefixes:
            more.extend((p[0][:k], p[1][:k]) for k in range(2, length(p)))
        for q in more:
            if length(q) <= limit and q not in seen:
                seen.add(q)
                todo.append(q)
    print("checked", counts.total(), "pending", len(todo), dict(counts))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, help="maximum tape length")
    parser.add_argument("--prefixes", action="store_true", help="also follow proper prefixes")
    parser.add_argument("--budget", type=int, default=50000, help="maximum tapes checked")
    args = parser.parse_args()
    main(args.limit, args.prefixes, args.budget)
