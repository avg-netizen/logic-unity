"""(i) Check L(n+1) = paired(n) ++ [(0,1,2,c,c+1)/2, (0,1,2,c,c+1,c+2)/3] ++ rel_c(L(n)), c = 2n+5,
for the actual first limit L(n) of the uncut pattern with n pairs, n = 1..N.
(ii) Check the descent correspondence  D_{n+1} = head ++ rel_c(D_n)  along all E(m)-paths
(m <= Mx, depth <= Dp; M moves run out, successor rows deleted) for n = 1..K.
Run from ROOT:  python3 -B lanes/opus/A-bo/recursive_limit.py N K Dp Mx
"""
import json, sys
sys.path.insert(0, 'tracks/A-reflection-algebra/code')
sys.path.insert(0, 'lanes/astra/A-twomarkers')
import blp
from uncut_pairs import paired


def run(p, lim=400):
    k = 0
    while blp.case(p) == 'M':
        p = blp.M(p); k += 1
        assert k < lim
    return p, k


def rel(c, p):
    rows, steps = p[0][1:], p[1][1:]
    out = tuple(tuple((x if i == len(rows) - 1 else x + c) if x < 3 else x + c for x in r)
                for i, r in enumerate(rows))
    return out, steps


def cat(*ps):
    return tuple(x for p in ps for x in p[0]), tuple(x for p in ps for x in p[1])


def head(n):
    c = 2*n + 5
    return cat(paired(n), (((0, 1, 2, c, c + 1), (0, 1, 2, c, c + 1, c + 2)), (2, 3)))


def step(p, m):
    c = blp.case(p)
    if c == 'successor':
        return run(blp.delete(p))[0]
    if c == 'limit':
        return run(blp.E(p, m))[0]
    return None


def main(N=16, K=3, Dp=4, Mx=2):
    Ls = {n: run(paired(n))[0] for n in range(1, N + 1)}
    rec_ok = all(Ls[n + 1] == cat(head(n), rel(2*n + 5, Ls[n])) for n in range(1, N))
    corr = {}
    for n in range(1, K + 1):
        c, H = 2*n + 5, head(n)
        checked, bad = 0, []
        frontier = [((), Ls[n], Ls[n + 1])]
        for _ in range(Dp):
            nxt = []
            for path, p, q in frontier:
                for m in range(1, Mx + 1):
                    a, b = step(p, m), step(q, m)
                    if a is None or b is None:
                        continue
                    checked += 1
                    if cat(H, rel(c, a)) != b:
                        bad.append(path + (m,)); continue
                    nxt.append((path + (m,), a, b))
            frontier = nxt
        corr[n] = {'checked': checked, 'divergent_paths': bad[:5]}
    return {'recursive_first_limit_n_le': N, 'recursive_ok': rec_ok, 'descent_correspondence': corr}


if __name__ == '__main__':
    print(json.dumps(main(*[int(x) for x in sys.argv[1:]]), indent=1))
