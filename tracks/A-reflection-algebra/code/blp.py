"""Qi's basic Laver patterns (blps) in general, with all of his operations.

Source: R. Qi, "Notes on Laver tables" (arXiv 2501.06733), Definitions 2.6, 2.10, 2.12,
2.15, 2.16, 2.20, 2.22, 2.24, with the correction of Definition 2.22 from the Jiang-Zhang
formalization report ("the suitable rows of p.Copied").  The figures of the paper are
generated in its TeX source from explicit row data; those data are reproduced below as
test vectors and named patterns (sources/qi-...-source.tex).

A blp is a pair (rows, steps); rows are increasing tuples of naturals, 1-based in the paper
and stored in a tuple (row i is rows[i-1]).
"""
from __future__ import annotations

ZERO = (((0, 1, 2), (0, 1, 2, 3)), (1, 1))


def blp(*rows_steps):
    """blp((0,1,2),1, (0,1,2,3),1, ...)"""
    rows = tuple(tuple(r) for r in rows_steps[0::2])
    steps = tuple(rows_steps[1::2])
    return rows, steps


def parse(seq):
    """Parse the paper's \\drawSequence data: entries, then -step, repeated."""
    rows, steps, cur = [], [], []
    for x in seq:
        if x < 0:
            rows.append(tuple(cur))
            steps.append(-x)
            cur = []
        else:
            cur.append(x)
    assert not cur
    return tuple(rows), tuple(steps)


def length(p):
    return len(p[0])


def is_blp(p) -> bool:
    rows, steps = p
    if len(rows) < 2 or rows[0] != (0, 1, 2) or rows[1] != (0, 1, 2, 3):
        return False
    for i, (s, l) in enumerate(zip(rows, steps), 1):
        if len(s) < 3 or any(a >= b for a, b in zip(s, s[1:])) or s[-2:] != (i, i + 1):
            return False
        n = len(s)
        if n % 2 == 1:
            ok = l == (n - 1) // 2
        elif n == 4:
            ok = l == 1
        else:
            ok = l in (n // 2, n // 2 - 1)
        if not ok:
            return False
    return True


def delete(p):
    return p[0][:-1], p[1][:-1]


def ap(s, t, l):
    """ap(s, t, l) of the paper; None where undefined."""
    if len(t) < l + 2 or t[-l - 2] <= 0:
        return None
    lim, a = t[-l - 1], t[-l - 2]
    out = []
    for x in s:
        if x > lim:
            return None
        if x < t[0]:
            out.append(x)
        elif x < a:
            if x not in t:
                return None
            out.append(t[t.index(x) + l])
        else:
            out.append(t[-2] + x - a)
    return tuple(out)


def copied(p):
    """p.Copied, or None if p is not copyable."""
    rows, steps = p
    n = len(rows)
    if n == 2:
        return None
    t, l = rows[-1], steps[-1]
    if len(t) < l + 2:
        return None
    a, b = t[-l - 2], t[-l - 1] - 1
    if a < 1:
        return None
    new_rows, new_steps = list(rows[:-1]), list(steps[:-1])
    for i in range(a, b + 1):
        r = ap(rows[i - 1], t, l)
        if r is None:
            return None
        new_rows.append(r)
        new_steps.append(steps[i - 1])
    return tuple(new_rows), tuple(new_steps)


def kind(p) -> str:
    rows, steps = p
    if len(rows) == 2:
        return "zero"
    s, l = rows[-1], steps[-1]
    if s[:3] == (0, 1, 2) and len(s) == 6 and l == 3:
        return "limit"
    if s[:3] == (0, 1, 2) and len(s) == 5:
        return "successor"
    return "transient"


def suitable(p, i) -> bool:
    s = p[0][i - 1]
    return len(s) > 3 and len(s) % 2 == 1


def comp(p, i, T):
    rows, steps = p
    T = sorted(T)
    u = len(T)
    if u == 0:
        return p
    s, l = rows[i - 1], steps[i - 1]
    assert suitable(p, i) and all(s[l - 1] < t < s[l] for t in T)
    new_rows, new_steps = list(rows[:i - 1]), list(steps[:i - 1])
    for r in range(u):
        row = s[:l] + tuple(T[:r + 1]) + s[l:-1] + tuple(range(i + 1, i + r + 2))
        new_rows.append(row)
        new_steps.append(l + r + 1)
    row = s[:l] + tuple(T) + s[l:-1] + tuple(range(i + 1, i + u + 2))
    new_rows.append(row)
    new_steps.append(l + u)
    for k in range(i, len(rows)):
        new_rows.append(tuple(x + u if x > i else x for x in rows[k]))
        new_steps.append(steps[k])
    return tuple(new_rows), tuple(new_steps)


def fullcomp(p, i):
    rows, steps = p
    s, l = rows[i - 1], steps[i - 1]
    xs = [s[l]]
    while xs[-1] > s[l - 1]:
        xs.append(rows[xs[-1] - 1][-3])
    return comp(p, i, xs[1:-1])


def M(p):
    """p.M (corrected form): Copied, then fullcomp at each suitable row of p.Copied, from
    the last such row to the first."""
    q = copied(p)
    assert q is not None
    for i in reversed([i for i in range(1, length(q) + 1) if suitable(q, i)]):
        q = fullcomp(q, i)
    return q


def E(p, m: int):
    assert kind(p) in ("limit", "successor")
    a = p[0][-1][-3]
    q = delete(p)
    for _ in range(m):
        n1 = length(q)
        q = copied((q[0] + ((a, n1 + 1, n1 + 2),), q[1] + (1,)))
        assert q is not None
    return q


def case(p) -> str:
    """Which clause of Definition 2.24 applies."""
    if length(p) == 2:
        return "zero"
    if copied(p) is None:
        return "del"
    k = kind(p)
    return k if k in ("successor", "limit") else "M"


# ---- named patterns, from the TeX source of the paper ---------------------------------
P_START = parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-2,2,3,4,5,6,-2])
P_FIG17 = parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-2,0,1,2,3,5,6,-2])
P_FIG18 = parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-2,0,1,2,3,5,6,-3,0,1,2,3,5,6,7,-3,0,1,3,5,7,8,-2])
P_INIT = parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-2,0,1,2,3,5,6,-3,0,1,2,3,5,6,7,-3,0,1,2,3,5,6,7,8,-3])
P_PRIME = parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-3,0,1,2,5,6,-2,0,1,2,6,7,-2])
P_OMEGA = parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-3])
P_BO = parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-2,0,1,2,5,6,-2,2,5,6,7,-1,0,1,2,5,7,8,-3])
P_EPS0_FIG = parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-2,0,1,2,5,6,-2,0,1,2,5,6,7,-3,5,6,7,8,-1,0,1,2,7,8,9,-3])
P_EP = parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-3,3,4,5,6,-1,0,1,2,5,6,7,-3])

# worked examples of the paper (input, output)
EX_COPY_1 = (parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-3]),
             parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,3,4,5,-1]))
EX_COPY_2 = (parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-2,2,3,5,6,-1]),
             parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-2,0,1,3,5,6,-2,0,1,3,5,6,7,-2]))
EX_E_2 = (P_OMEGA, parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,4,5,-2,0,1,2,5,6,-2,0,1,2,6,7,-2]))
EX_FULLCOMP_5 = (EX_COPY_2[1],
                 parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-2,0,1,2,3,5,6,-3,0,1,2,3,5,6,7,-3,0,1,3,5,7,8,-2]))
EX_CASE3 = (parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-3,0,1,2,5,6,-2]),
            parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-3,0,1,5,6,-1,0,1,5,6,7,-2,0,1,5,6,7,8,-3,
                   0,1,8,9,-1,0,1,8,9,10,-2,0,1,8,9,10,11,-3,0,1,11,12,-1,0,1,11,12,13,-2,0,1,11,12,13,14,-3]))


def chain(p, ops: str):
    """Apply a dotted chain like 'del.M.M.E(1)'."""
    for op in ops.split("."):
        if op == "del":
            p = delete(p)
        elif op == "M":
            p = M(p)
        elif op == "Copied":
            p = copied(p)
        elif op.startswith("E("):
            p = E(p, int(op[2:-1]))
        else:
            raise ValueError(op)
    return p


def show(p) -> str:
    return " ".join("(" + ",".join(map(str, r)) + ")/" + str(l) for r, l in zip(*p))
