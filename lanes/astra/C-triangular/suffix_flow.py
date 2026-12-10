"""Find sums of comparisons with prescribed signs at four f exponents.

An LP nominates paths. Only exact path replay and incidence balance constitute
a certificate. Binary words are represented by their integer with leading 1.
"""

from collections import defaultdict
from functools import lru_cache
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


@lru_cache(None)
def orbit(n):
    seen = set()
    while n > 1 and n not in seen:
        seen.add(n)
        n = n // 2 if n % 2 == 0 else (3*n+1)//2
    return seen | {1}


def value(p, q, k):
    return ((p << k) - 1) * (1 << (q.bit_length()-1)) + q


def find_certificate(prefixes, suffix_limit, signs, exponents=(0, 1, 2, 3)):
    nodes = [(p, q) for p in prefixes for q in range(1, suffix_limit)]
    size = len(nodes)
    row, col, data, edges, cost = [], [], [], [], []
    for k, sign in enumerate(signs):
        lookup = defaultdict(list)
        for j, (p, q) in enumerate(nodes):
            lookup[value(p, q, exponents[k])].append(j)
        for a, (p, q) in enumerate(nodes):
            start = value(p, q, exponents[k])
            for end in orbit(start):
                for b in lookup.get(end, ()):
                    if a == b:
                        continue
                    idx = len(edges)
                    edges.append((k, a, b))
                    cost.append(1 + 0.00001*(start+end))
                    for block in (range(3) if k == 3 else [k]):
                        for j, orientation in [(a, 1), (b, -1)]:
                            row.append(block*size+j)
                            col.append(idx)
                            data.append(sign * orientation * (1 if k < 3 else -1))
                    if k == 3:
                        for j, orientation in [(a, 1), (b, -1)]:
                            row.append(3*size+prefixes.index(nodes[j][0]))
                            col.append(idx)
                            data.append(orientation)
                        if start != end:
                            row.append(3*size+len(prefixes))
                            col.append(idx)
                            data.append(1)
    last = 3*size+len(prefixes)
    matrix = coo_matrix((data, (row, col)), shape=(last+1, len(cost))).tocsr()
    result = linprog(cost, A_eq=matrix, b_eq=[0]*last+[1], bounds=(0, None), method="highs")
    if result.success:
        return [(k, nodes[a], nodes[b], weight) for (k, a, b), weight in zip(edges, result.x)
                if weight > 1e-7]


if __name__ == "__main__":
    for bound, limit in [(2, 256), (4, 16), (8, 16), (16, 16), (8, 32), (16, 32)]:
        certificate = find_certificate(list(range(1, bound)), limit, [1, -1, -1, 1])
        if certificate:
            print("Candidate", bound, limit, certificate, flush=True)
            break
        print("No LP candidate", bound, limit, flush=True)
