#!/usr/bin/env python3
"""
Independent probe of width-uniform Hunter-style stability rules on:
  - Floor.F (bo/five)
  - Two-pair tape (widths 4..9, stamps 1..4)
  - P_INIT (arbitrary width)

Implemented from scratch directly from Qi's BLP definitions (arXiv:2501.06733v5).
First catalogs the exact row shapes and transition types below the two-pair tape,
then tests candidate width-uniform stability assignments using Hunter Lemma 2.6.
"""

from collections import Counter, defaultdict, deque

# ---------------------------------------------------------------------------
# 1. General Raw BLP Engine (from scratch)
# ---------------------------------------------------------------------------

def ap_row(s, t, l):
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
    rows, steps = p
    if len(rows) <= 2:
        return None
    t, l = rows[-1], steps[-1]
    if len(t) < l + 2:
        return None
    a, b = t[-l - 2], t[-l - 1] - 1
    if a < 1 or b >= len(rows):
        return None
    nr, ns = list(rows[:-1]), list(steps[:-1])
    for i in range(a, b + 1):
        r = ap_row(rows[i - 1], t, l)
        if r is None:
            return None
        nr.append(r)
        ns.append(steps[i - 1])
    return tuple(nr), tuple(ns)

def suitable(p, i):
    s = p[0][i - 1]
    return len(s) > 3 and len(s) % 2 == 1

def comp(p, i, T):
    rows, steps = p
    T = sorted(T)
    u = len(T)
    if u == 0:
        return p
    s, l = rows[i - 1], steps[i - 1]
    nr, ns = list(rows[: i - 1]), list(steps[: i - 1])
    for r in range(u):
        row = s[:l] + tuple(T[: r + 1]) + s[l:-1] + tuple(range(i + 1, i + r + 2))
        nr.append(row)
        ns.append(l + r + 1)
    row = s[:l] + tuple(T) + s[l:-1] + tuple(range(i + 1, i + u + 2))
    nr.append(row)
    ns.append(l + u)
    for k in range(i, len(rows)):
        nr.append(tuple(x + u if x > i else x for x in rows[k]))
        ns.append(steps[k])
    return tuple(nr), tuple(ns)

def fullcomp(p, i):
    rows, steps = p
    s, l = rows[i - 1], steps[i - 1]
    xs = [s[l]]
    while xs[-1] > s[l - 1]:
        xs.append(rows[xs[-1] - 1][-3])
    return comp(p, i, xs[1:-1])

def M_step(p):
    q = copied(p)
    assert q is not None
    added = 0
    for i in reversed([i for i in range(1, len(q[0]) + 1) if suitable(q, i)]):
        before = len(q[0])
        q = fullcomp(q, i)
        added += len(q[0]) - before
    return q, added

def E_step(p, m):
    a = p[0][-1][-3]
    q = (p[0][:-1], p[1][:-1])
    for _ in range(m):
        n1 = len(q[0])
        q = copied((q[0] + ((a, n1 + 1, n1 + 2),), q[1] + (1,)))
        assert q is not None
    return q

def raw_case(p):
    rows, steps = p
    if len(rows) == 2:
        return "zero"
    if copied(p) is None:
        return "del"
    s, l = rows[-1], steps[-1]
    if s[:3] == (0, 1, 2) and len(s) == 6 and l == 3:
        return "limit"
    if s[:3] == (0, 1, 2) and len(s) == 5:
        return "successor"
    return "M"

def show(p):
    return " ".join("(" + ",".join(map(str, r)) + ")/" + str(l) for r, l in zip(*p))

TWO_PAIR = (
    ((0, 1, 2), (0, 1, 2, 3), (0, 1, 2, 3, 4), (2, 3, 4, 5), (2, 3, 5, 6)),
    (1, 1, 2, 1, 1),
)

FLOOR_F = (
    ((0, 1, 2), (0, 1, 2, 3), (0, 1, 2, 3, 4), (2, 3, 4, 5), (0, 1, 2, 3, 5, 6)),
    (1, 1, 2, 1, 3),
)

# ---------------------------------------------------------------------------
# 2. Catalog the Two-Pair Tape Shapes & Plain vs Completion M-Steps
# ---------------------------------------------------------------------------

def catalog_two_pair(max_len=24, max_nodes=4000):
    q = deque([TWO_PAIR])
    seen = {TWO_PAIR}
    shapes = Counter()
    examples = {}
    comp_examples = []
    visited = 0
    while q and visited < max_nodes:
        p = q.popleft()
        visited += 1
        rows, steps = p
        for k in range(3, len(rows) + 1):
            s, l = rows[k - 1], steps[k - 1]
            m_moved = len(s) - l - 2
            sig = (len(s), l, m_moved, "base" if s[:3] == (0, 1, 2) else "nonbase")
            shapes[sig] += 1
            if sig not in examples:
                examples[sig] = (k, s, l, p)
        c = raw_case(p)
        kids = []
        if c in ("del", "successor"):
            kids = [(rows[:-1], steps[:-1])]
        elif c == "M":
            nxt, added = M_step(p)
            kids = [nxt]
            if added > 0 and len(comp_examples) < 5:
                comp_examples.append((p, nxt, added))
        elif c == "limit":
            kids = [E_step(p, 1), E_step(p, 2)]
        # Also include prefix cuts (for Under)
        for j in range(3, len(rows)):
            kids.append((rows[:j], steps[:j]))
        for nxt in kids:
            if len(nxt[0]) <= max_len and nxt not in seen:
                seen.add(nxt)
                q.append(nxt)

    print(f"=== TWO-PAIR CATALOG (visited={visited}, seen={len(seen)}, max_len={max_len}) ===")
    for sig, cnt in sorted(shapes.items()):
        k, s, l, _ = examples[sig]
        print(f"  shape (w={sig[0]}, l={sig[1]}, M={sig[2]}, {sig[3]:7s}): {cnt:6d}  e.g. row {k}: {s}/{l}")
    print(f"\nFirst {len(comp_examples)} completion M-steps:")
    for p, nxt, added in comp_examples:
        print(f"  added={added}: last={p[0][-1]}/{p[1][-1]} (len {len(p[0])} -> {len(nxt[0])})")
        print(f"    P[3..]: {show((p[0][2:], p[1][2:]))}")
        print(f"    Q[3..]: {show((nxt[0][2:], nxt[1][2:]))}")

# ---------------------------------------------------------------------------
# 3. Test Width-Uniform Stability Rule on Plain M-Steps (No Completion)
# ---------------------------------------------------------------------------

def closure(D, rels):
    R = [set() for _ in range(D)]
    for u, v, m in rels:
        for d in range(min(m + 1, D)):
            R[d].add((u, v))
    changed = True
    while changed:
        changed = False
        for m in range(D):
            S = R[m]
            new = set()
            succ = defaultdict(set)
            pred = defaultdict(set)
            for a, b in S:
                succ[a].add(b)
                pred[b].add(a)
            for a, b in S:
                for c in succ[b]:
                    if (a, c) not in S:
                        new.add((a, c))
            for c, ps in pred.items():
                ps = sorted(ps)
                for i in range(len(ps)):
                    for j in range(i + 1, len(ps)):
                        if (ps[i], ps[j]) not in S:
                            new.add((ps[i], ps[j]))
            if m == 0:
                for a, c in S:
                    for b in range(a + 1, c):
                        if (a, b) not in S:
                            new.add((a, b))
            if new:
                S |= new
                changed = True
    return R

def required_uniform(rows, steps):
    """
    Width-uniform candidate rule for any row s/l at address k = s[-2]:
      Let M = len(s) - l - 2 (number of moved names strictly below a = s[M]).
      - If base limit (0,1,2,j,k,k+1)/3: (2, k, 1), (j, k, 0)
      - If base root (0,1,2,k,k+1)/2: (2, k, 1)
      - Otherwise (general row with anchor a = s[M], upper cut b = s[M+1]):
          * Anchor a has degree M (or M+1 if pair-like? Let's test M first!)
          * All entries from a to b (i.e. a, and b if b < k) have degree M
          * Targets strictly between b and k: s[M+2 .. len(s)-3]:
              Wait: for w6(x,y,z,j,k)/3, M=1, j has degree 0 = M-1.
              For w8(x1,x2,a,b,t1,t2,k,k+1)/4, M=2, t1, t2 have degree 1 = M-1 (or 0, 1)?
              Let's test giving EVERY target t in (b, k) degree M - 1!
    """
    out = []
    for k in range(3, len(rows) + 1):
        s, l = rows[k - 1], steps[k - 1]
        if s[:3] == (0, 1, 2) and len(s) == 5 and l == 2:
            out.append((2, k, 1))
            continue
        if s[:3] == (0, 1, 2) and len(s) == 6 and l == 3:
            out.append((2, k, 1))
            out.append((s[3], k, 0))
            continue
        M = len(s) - l - 2
        if M < 0:
            continue
        a = s[M]
        b = s[M + 1]
        # Base entries a (and b if b < k) at degree M
        if a > 0:
            out.append((a, k, M))
        if b < k and b > 0:
            out.append((b, k, M))
        # Targets strictly in (b, k) at degree max(0, M - 1)
        for u in s[M + 2 : -2]:
            if u > 0:
                out.append((u, k, max(0, M - 1)))
    return out

def test_uniform(name, start, max_len=24, budget=1500):
    q = deque([start])
    seen = {start}
    stats = Counter()
    fails = {}
    checked = 0
    while q and checked < budget:
        p = q.popleft()
        rows, steps = p
        c = raw_case(p)
        k = len(rows)
        t, l = rows[-1], steps[-1]

        # Test plain one-reflection steps (limit or M with 0 completion rows added)
        if c == "limit":
            a0, n, nxt, src0 = t[3], 0, E_step(p, 1), t[3]
            tag = "limit"
            do_check = True
        elif c == "M":
            nxt, added = M_step(p)
            if added == 0:
                M = len(t) - l - 2
                a0, n, src0 = t[M], M, t[M]
                tag = f"M_w{len(t)}/l{l}_M{M}"
                do_check = True
            else:
                do_check = False
        else:
            do_check = False

        if do_check:
            checked += 1
            D = max(4, n + 2)
            cl = closure(D, required_uniform(rows, steps))
            if (a0, k) not in cl[n]:
                stats[(tag, "anchor_missing")] += 1
                fails.setdefault((tag, "anchor_missing"), (p, (a0, k, n)))
            else:
                qrows, qsteps = nxt
                def term(u):
                    if u < a0:
                        return ("X", u)
                    if u < k:
                        return ("R", u)
                    return ("O", src0 + (u - k))
                bad = None
                for u, v, m in required_uniform(qrows, qsteps):
                    (tu, u0), (tv, v0) = term(u), term(v)
                    if tu == "R" and tv == "O":
                        ok = m < n and (u0, k) in cl[m] and (v0 == a0 or (a0, v0) in cl[m])
                    else:
                        ok = (u0, v0) in cl[m]
                    if not ok:
                        bad = (f"{tu}->{tv}", (u, v, m), qrows[v - 1], qsteps[v - 1])
                        break
                if bad is None:
                    stats[(tag, "ok")] += 1
                else:
                    key = (tag, f"FAIL_{bad[0]}_m{bad[1][2]}_w{len(bad[2])}/{bad[3]}")
                    stats[key] += 1
                    fails.setdefault(key, (p, nxt, bad))

        # Expand BFS
        kids = []
        if c in ("del", "successor"):
            kids = [(rows[:-1], steps[:-1])]
        elif c == "M":
            nxt2, _ = M_step(p)
            kids = [nxt2]
        elif c == "limit":
            kids = [E_step(p, 1), E_step(p, 2)]
        for j in range(3, len(rows)):
            kids.append((rows[:j], steps[:j]))
        for nxt2 in kids:
            if len(nxt2[0]) <= max_len and nxt2 not in seen:
                seen.add(nxt2)
                q.append(nxt2)

    print(f"\n=== UNIFORM STABILITY CHECK: {name} (checked={checked}, max_len={max_len}) ===")
    for k_stat, cnt in sorted(stats.items()):
        print(f"  {k_stat}: {cnt}")
    for k_fail, data in list(fails.items())[:5]:
        print(f"\n  [FIRST FAILURE {k_fail}]")
        p = data[0]
        print(f"    P[3..]: {show((p[0][2:], p[1][2:]))}")
        if len(data) == 3:
            print(f"    bad: {data[2]}")
        else:
            print(f"    info: {data[1]}")

if __name__ == "__main__":
    catalog_two_pair(max_len=24, max_nodes=3000)
    test_uniform("Floor.F", FLOOR_F, max_len=24, budget=1500)
    test_uniform("TWO_PAIR", TWO_PAIR, max_len=24, budget=1500)
