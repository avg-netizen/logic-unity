"""I1 component 12: Qi's evaluator f versus Laver's F, computed in the finite Laver tables.

Everything here is a finite, unconditional computation in the tables A_n (Dougherty-Jech
1997 Theorem 3.1', elements 1..2^n with 2^n the identity / "0").  No large-cardinal statement
is used or checked.

Reading of A_n as a finite-horizon embedding algebra (Dougherty-Jech §§7-8): the element a
(1 <= a < 2^n) stands for the embedding j_a = j.j...j (left power), with

    cr(a)       = v2(a)                                  (Prop. 8.3, gamma_k = k)
    act(a, k)   = v2(a *_n 2^k)  if a *_n 2^k != 2^n      (Sect. 7: e_a(k) = s(a . 2^k))
                = None ("undecided, >= n")  otherwise,   for 0 <= k < n.

Sections of the output:
  F            : [u_k]_n and F(k) = max{m : [u_k]_m = 0} as far as the tables decide.
  laws         : the self-application laws on the active (decided) support, exhaustively:
                 cr(a*b) = act(a, cr b);  act(a*b, act(a,k)) = act(a, act(b,k));
                 crit = least moved point; FLS (a*b = 0 or a*b > a).
  realizations : all realizations of small Qi blps inside A_n (rows realized by elements,
                 cardinals = critical indices < n, base m-lined), least last cardinal, and
                 Qi's predicted bound  theta_last - theta_0 >= 2^f(p,m)  (Thm 2.25 + LIN).
  shortfall    : for each realization, which applications a_i * a_k the pattern can name
                 (Qi's ap defined) and which exist in the table but the pattern cannot name.
  generator    : the term-labelled pattern "j, j.j, j.(j.j), ..." (critical sequence of the
                 generator) is realized in A_n exactly when [u_k]_n != 0.
"""
from __future__ import annotations

import itertools
import json
import sys
import time

sys.setrecursionlimit(10000)
from embedding_algebra import rows  # compressed A_n
import blp as B


def mul(n, a, b):
    N = 1 << n
    if a == N:
        return b
    r = rows(n)[a]
    return r[(b - 1) % len(r)]


def v2(x):
    return (x & -x).bit_length() - 1


def act(n, a, k):
    """Decided image of critical point k under a in A_n, or None."""
    N = 1 << n
    if a == N:
        return k
    v = mul(n, a, 1 << k) if k < n else N
    return None if v == N else v2(v)


def u_value(n, k):
    """[u_k]_n in {1..2^n} (2^n = identity); u_0 = 1, u_(k+1) = 1 . u_k."""
    if n == 0:
        return 1
    x = 1
    for _ in range(k):
        x = mul(n, 1, x)
    return x


# ---------------------------------------------------------------------------- F
def section_F(nmax):
    out = {"u_k_nonzero_first_level": {}, "values": {}}
    for k in range(0, 6):
        first = None
        vals = []
        for n in range(0, nmax + 1):
            N = 1 << n
            v = u_value(n, k) if n > 0 else 1
            vals.append(v if v != N else 0)
            if first is None and v != N:
                first = n
        out["values"][k] = vals
        out["u_k_nonzero_first_level"][k] = first
    out["F"] = {k: (f - 1 if f is not None else ">= %d" % nmax)
                for k, f in out["u_k_nonzero_first_level"].items()}
    # critical sequence of the generator 1 inside A_n
    crit_seq = {}
    for n in range(1, nmax + 1):
        seq = [0]
        while True:
            x = act(n, 1, seq[-1])
            if x is None:
                break
            seq.append(x)
        crit_seq[n] = seq
    out["critical_sequence_of_generator_by_level"] = crit_seq
    # generator pattern realized at level n  <=>  [u_k]_n != 0
    agree = True
    for n in range(1, nmax + 1):
        for k in range(0, 6):
            realized = len(crit_seq[n]) >= k + 1
            nonzero = u_value(n, k) != (1 << n)
            if realized != nonzero:
                agree = False
    out["generator_pattern_iff_u_k_nonzero"] = agree
    return out


# ---------------------------------------------------------------------------- laws
def section_laws(nmax):
    res = {}
    for n in range(1, nmax + 1):
        N = 1 << n
        A = {a: [act(n, a, k) for k in range(n)] for a in range(1, N)}
        c = dict(crit_law=0, crit_law_zero=0, conj=0, least=0, fls=0, viol=[])
        for a in range(1, N):
            # crit is least moved point (on the decided part)
            cr = v2(a)
            ok = all(A[a][k] == k for k in range(cr)) and (A[a][cr] is None or A[a][cr] > cr)
            c["least"] += 1
            if not ok:
                c["viol"].append(("least", a))
            for b in range(1, N):
                ab = mul(n, a, b)
                if not (ab == N or ab > a):
                    c["viol"].append(("fls", a, b))
                c["fls"] += 1
                img = A[a][v2(b)]
                if ab == N:
                    c["crit_law_zero"] += 1
                    if img is not None:
                        c["viol"].append(("crit0", a, b))
                else:
                    c["crit_law"] += 1
                    if img != v2(ab):
                        c["viol"].append(("crit", a, b))
                    for k in range(n):
                        x, y = A[a][k], A[b][k]
                        if x is None or y is None:
                            continue
                        z = A[a][y] if y < n else None
                        w = A[ab][x] if x < n else None
                        if z is not None and w is not None:
                            c["conj"] += 1
                            if z != w:
                                c["viol"].append(("conj", a, b, k))
        c["viol"] = c["viol"][:10]
        res[n] = c
    return res


# ---------------------------------------------------------------------------- Qi f
def qi_f(p, m, budget=3000):
    """Qi Def. 2.24 (as in blp.py / QiEvaluator.eval), with a step budget; None if out."""
    steps = [0]

    def f(p, m):
        steps[0] += 1
        if steps[0] > budget:
            raise TimeoutError
        c = B.case(p)
        if c == "zero":
            return m * 2 ** m
        if c == "del":
            return f(B.delete(p), m)
        if c == "successor":
            x = m
            for _ in range(2 ** m):
                x = f(B.delete(p), x)
                if x > 64:
                    raise OverflowError  # bound already beyond every table we use
            return x
        if c == "limit":
            return f(B.E(p, m), m)
        return f(B.M(p), m)

    try:
        return f(p, m)
    except (TimeoutError, OverflowError, RecursionError):
        return None


def all_blps(length):
    """All blps of a given length (rows 1, 2 fixed), as in blp_census."""
    def rows_for(i):
        out = []
        for size in range(3, i + 3):
            for pre in itertools.combinations(range(0, i), size - 2):
                s = tuple(pre) + (i, i + 1)
                n = len(s)
                if n % 2 == 1:
                    ls = [(n - 1) // 2]
                elif n == 4:
                    ls = [1]
                else:
                    ls = [n // 2, n // 2 - 1]
                for l in ls:
                    out.append((s, l))
        return out
    choices = [rows_for(i) for i in range(3, length + 1)]
    for combo in itertools.product(*choices):
        p = (((0, 1, 2), (0, 1, 2, 3)) + tuple(s for s, _ in combo), (1, 1) + tuple(l for _, l in combo))
        if B.is_blp(p):
            yield p


# ---------------------------------------------------------------------------- realizations
class Table:
    def __init__(self, n):
        self.n = n
        N = 1 << n
        self.N = N
        self.A = {a: tuple(act(n, a, k) for k in range(n)) for a in range(1, N)}
        self.by_crit = {c: [a for a in range(1, N) if v2(a) == c] for c in range(n)}


def realize(T: Table, p, m, limit=None):
    """All realizations of blp p with base m-lined inside A_n.

    Returns list of (thetas, elements).  thetas[i] is a critical index < n."""
    rows_, steps = p
    L = len(rows_)
    out = []

    def lined(th0, th1, th2, m):
        # exists th1 = t0 < ... < tm = th2 and l_i: th0 -> t_{i-1} -> t_i
        if m == 0:
            return th1 == th2
        for a in T.by_crit[th0]:
            if T.A[a][th0] == th1:
                pass
        # dynamic programming over intermediate points
        reach = {th1}
        for _ in range(m):
            nxt = set()
            for t in reach:
                for a in T.by_crit[th0]:
                    if T.A[a][th0] == t:
                        y = T.A[a][t] if t < T.n else None
                        if y is not None and y <= th2:
                            nxt.add(y)
            reach = nxt
        return th2 in reach

    def rec(i, theta, elems):
        if limit is not None and len(out) >= limit:
            return
        if i == L:
            if lined(theta[0], theta[1], theta[2], m):
                out.append((tuple(theta), tuple(elems)))
            return
        s, l = rows_[i], steps[i]
        crit = theta[s[0]] if s[0] < len(theta) else None
        if crit is None:
            return
        for a in T.by_crit[crit]:
            ok = True
            new = None
            for t in range(len(s) - l):
                src, dst = s[t], s[t + l]
                if src >= len(theta):
                    ok = False
                    break
                y = T.A[a][theta[src]]
                if y is None:
                    ok = False
                    break
                if dst < len(theta):
                    if theta[dst] != y:
                        ok = False
                        break
                else:
                    # dst must be the new cardinal i+2 (index i+1 in 0-based rows => theta_{i+2})
                    if dst != len(theta) or y <= theta[-1]:
                        ok = False
                        break
                    new = y
            if not ok:
                continue
            if i == 0:
                # row 1 = (0,1,2): theta_0 = crit, theta_1, theta_2 are defined by it
                pass
            rec(i + 1, theta + ([new] if new is not None else []), elems + [a])

    # row 1 (0,1,2)/1 defines theta_0..theta_2
    for c in range(T.n):
        for a in T.by_crit[c]:
            t1 = T.A[a][c]
            if t1 is None:
                continue
            t2 = T.A[a][t1] if t1 < T.n else None
            if t2 is None:
                continue
            rec(1, [c, t1, t2], [a])
    return out


def ap_reason(s, t, l):
    if len(t) < l + 2 or t[-l - 2] <= 0:
        return "no-source-block"
    lim, a = t[-l - 1], t[-l - 2]
    for x in s:
        if x > lim:
            return "no-room-above"
        if t[0] <= x < a and x not in t:
            return "unnamed-preimage"
    return None


def shortfall(T: Table, p, real):
    """For one realization: compare Qi's ap with the table product a_i * a_k."""
    rows_, steps = p
    theta, el = real
    stats = dict(pairs=0, ap_defined=0, ap_agrees=0, ap_disagrees=0,
                 undefined_but_product_has_named_crit=0, undefined_reasons={})
    for i in range(len(rows_)):
        for k in range(len(rows_)):
            if i == k:
                continue
            t, l = rows_[i], steps[i]
            s = rows_[k]
            stats["pairs"] += 1
            r = ap_reason(s, t, l)
            prod = mul(T.n, el[i], el[k])
            if r is None:
                stats["ap_defined"] += 1
                q = B.ap(s, t, l)
                # predicted action of the product on named points, Lemma 2.8
                ok = prod != T.N and v2(prod) == theta[q[0]] if q[0] < len(theta) else False
                lk = steps[k]
                for u in range(len(q) - lk):
                    if q[u] >= len(theta) or q[u + lk] >= len(theta):
                        ok = False
                        break
                    y = T.A[prod][theta[q[u]]] if prod != T.N else None
                    if y != theta[q[u + lk]]:
                        ok = False
                        break
                stats["ap_agrees" if ok else "ap_disagrees"] += 1
            else:
                stats["undefined_reasons"][r] = stats["undefined_reasons"].get(r, 0) + 1
                if prod != T.N and v2(prod) in theta:
                    stats["undefined_but_product_has_named_crit"] += 1
    return stats


def row_ambiguity(T: Table, p, real):
    """Elements realizing the same row (same named action) whose products with another
    realized row differ on the named cardinals: the pattern does not determine a.b."""
    rows_, steps = p
    theta, el = real
    found = []
    for i in range(len(rows_)):
        s, l = rows_[i], steps[i]
        crit = theta[s[0]]
        same = []
        for a in T.by_crit[crit]:
            if all(T.A[a][theta[s[t]]] == theta[s[t + l]] for t in range(len(s) - l)):
                same.append(a)
        for k in range(len(rows_)):
            if k == i:
                continue
            sigs = {}
            for a in same:
                prod = mul(T.n, a, el[k])
                sig = (v2(prod) if prod != T.N else None,
                       tuple(T.A[prod][x] if prod != T.N else None for x in theta))
                sigs.setdefault(sig, []).append(a)
            if len(sigs) > 1:
                found.append({"row": i + 1, "realizers": len(same), "applied_to_row": k + 1,
                              "distinct_product_behaviours_on_named_points": len(sigs)})
    return found


def section_realizations(n_list, max_len=4, m_list=(1, 2)):
    out = {}
    pats = {"zero": B.ZERO}
    for L in (3, max_len):
        for idx, p in enumerate(all_blps(L)):
            pats["len%d_%03d" % (L, idx)] = p
    for name in ("P_OMEGA",):
        pats[name] = getattr(B, name)
    fvals = {}
    mfor = {name: (m_list if not name.startswith("len%d" % max_len) else (1,)) for name in pats}
    t0 = time.time()
    for name, p in pats.items():
        for m in mfor[name]:
            fvals[(name, m)] = qi_f(p, m)
    print("f values: %.1fs" % (time.time() - t0), file=sys.stderr, flush=True)
    for n in n_list:
        t0 = time.time()
        T = Table(n)
        res = {}
        for name, p in pats.items():
            for m in mfor[name]:
                R = realize(T, p, m)
                f = fvals[(name, m)]
                entry = {"pattern": B.show(p), "case": B.case(p), "m": m,
                         "f": f if f is not None else "> 64 or out of budget",
                         "predicted_min_span": (2 ** f) if f is not None else "> 2^64",
                         "realizations": len(R)}
                if R:
                    spans = [th[-1] - th[0] for th, _ in R]
                    entry["min_span_observed"] = min(spans)
                    entry["bound_respected"] = (f is not None and min(spans) >= 2 ** f)
                    best = min(R, key=lambda r: (r[0][-1] - r[0][0], r[0]))
                    entry["least_realization"] = {"thetas": best[0], "elements": best[1]}
                    entry["shortfall_least"] = shortfall(T, p, best)
                    amb = row_ambiguity(T, p, best)
                    entry["row_ambiguity_least"] = amb[:4]
                    entry["row_ambiguity_count"] = len(amb)
                else:
                    entry["bound_respected"] = True if f is None or 2 ** f >= n else "no realization although bound < n"
                res["%s/m=%d" % (name, m)] = entry
        out[n] = {"seconds": round(time.time() - t0, 1), "patterns": res}
        print("realizations n=%d: %.1fs" % (n, time.time() - t0), file=sys.stderr, flush=True)
    return out


def main():
    nF = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    nL = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    nR = [int(x) for x in sys.argv[3].split(",")] if len(sys.argv) > 3 else [8, 12]
    out = {"what": __doc__.strip().splitlines()[0]}
    out["F"] = section_F(nF)
    print("F done", file=sys.stderr, flush=True)
    out["laws"] = section_laws(nL)
    print("laws done", file=sys.stderr, flush=True)
    out["realizations"] = section_realizations(nR)
    json.dump(out, sys.stdout, indent=1, default=str)
    print()


if __name__ == "__main__":
    main()
