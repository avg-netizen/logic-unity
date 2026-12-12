"""Bounded literal checks for the run 2 formulas. Run with python3 -B."""
from packets import blp, pack, unpack

base = unpack(blp.ZERO)
root = (2, (0, 1, 2))


def pair(b, c):
    return (1, (b, c))


def move(w):
    p = pack(w)
    assert blp.case(p) == "M"
    return unpack(blp.M(p))


def block(left, b, c, q):
    j = len(left)-2
    rows = [(m+3, left[:m+3]+(b,)+tuple(range(c, c+m))) for m in range(j)]
    return rows + [(j+2, left+(b,)+tuple(range(c, c+j)))] + [pair(b, c)]*q


def stages(k):
    w = base+[root]+[pair(2, 3)]*k
    past = base
    left, b, c = (0, 1), 2, 3
    for j in range(k+1):
        assert w == past+block(left, b, c, k-j)
        if j < k:
            past, w = w[:-1], move(w)
            left, b, c = left+(b,), c, c+k
    assert len(w[-1][1])+2 == 2*k+5
    y, z, n = c-k, c, c+k
    v = (y,)+tuple(range(z, n))
    lower = w[:-1]+block(v[:-1], n-1, n, 0)
    w = move(w)
    assert w == lower+[pair(n-1, n)]
    w = move(w)
    assert w == lower+block(v, n, n+k-1, 0)
    if k == 2:
        assert move(w)[-1] == (4, (0, 1, 2, 3, 9, 10))
        for _ in range(4):
            w = move(w)
        assert blp.case(pack(w)) == "limit"
        assert unpack(blp.E(pack(w), 1))[-1] == (3, (5, 7, 8, 9))
        print("k=2 after eight M", w)


def project(w):
    return [(1, x[2:]) if l == 2 and len(x) == 4 else (l, x) for l, x in w]


def bare(n):
    return base + [r for i in range(3, 3+2*n, 2) for r in (root, pair(2, i))]


def check_bo(n):
    p = unpack(blp.P_BO)[:4] + bare(n+1)[4:]
    q = bare(n+1)
    if n == 2:
        assert p == unpack(blp.E(blp.P_BO, 1))
        u = move(move(q))
        assert u[-2:] == [(2, (7, 8, 9)), pair(9, 12)]
        assert unpack(blp.copied(pack(u)))[-1] == (2, (7, 8, 12))
        assert move(u)[-2:] == [(3, (7, 8, 9, 12)), (3, (7, 8, 9, 12, 13))]
    skipped = 0
    for _ in range(3*n+4):
        assert project(p) == q
        r = move(p)
        if project(p)[-1] != p[-1]:
            skipped += 1
        else:
            q = move(q)
        p = r
    assert blp.case(pack(p)) == blp.case(pack(q)) == "limit"
    assert project(p) == q and skipped == 1
    if n == 2:
        print("bare 3 after nine M", q)


if __name__ == "__main__":
    for k in range(2, 33):
        stages(k)
    print("k=2..32, all stages through k+2")
    for n in range(1, 25):
        check_bo(n)
    print("n=1..24, one contracted step per first-limit trace")
