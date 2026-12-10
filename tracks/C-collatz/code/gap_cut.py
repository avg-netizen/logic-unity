"""C-R06.  Cutting planes for the degree-2 programme of gap_potentials.py.

maximize s  subject to
    weights in [0, 1], Moebius non-negativity,
    V(u l v) - V(u r v) >= 0          for every rule and every context in the working set,
    V(u l v) - V(u r v) >= s          for the chosen rule.
An oracle evaluates every context pair up to a length bound exactly (vectorized) and adds
the most violated ones.  s* = 0 on some finite working set proves that no potential of
degree <= 2 orients the system with that rule strict; the dual multipliers are a finite
certificate ("virtual cycle").

STATUS (C-R06): exploratory, not concluded.  Each iteration takes tens of seconds and the
margin was still positive when the runs were stopped (s* about 0.69 after 4,300 rows).
Superseded by orbit_certificates.py.
"""
from __future__ import annotations

import itertools
import json
import sys
import time
from collections import Counter

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, lil_matrix

from gap_potentials import NG, NS, NVAR, RULES, SYM, enc, moebius_rows, stats, var_index

NP_ = NS * NG            # profile dimension


def alph(w):
    m = 0
    for a in w:
        m |= 1 << a
    return m


class Oracle:
    def __init__(self, maxlen):
        self.ctxs = []
        for n in range(maxlen + 1):
            self.ctxs.extend(itertools.product(range(NS), repeat=n))
        U = len(self.ctxs)
        P = lil_matrix((U, NP_))
        Q = lil_matrix((U, NP_))
        for k, w in enumerate(self.ctxs):
            G = 0
            for a in reversed(w):            # left context: letters to the right inside u
                P[k, a * NG + G] += 1
                G |= 1 << a
            G = 0
            for b in w:                      # right context: letters to the left inside v
                Q[k, G * NS + b] += 1
                G |= 1 << b
        self.P, self.Q = P.tocsr(), Q.tocsr()
        gg = np.arange(NG)
        self.OR = gg[:, None] | gg[None, :]

    def values(self, x, rule):
        """Matrix of V(u l v) - V(u r v) over all context pairs."""
        c, g = x[:NS], x[NS:].reshape(NS, NG, NS)
        L, R = enc(RULES[rule][0]), enc(RULES[rule][1])

        def parts(W):
            const = sum(c[a] for a in W)
            for i in range(len(W)):
                for j in range(i + 1, len(W)):
                    const += g[W[i], alph(W[i + 1:j]), W[j]]
            al = np.zeros((NS, NG))              # (a, G): pairs (u-position, W-position)
            be = np.zeros((NG, NS))              # (G', b): pairs (W-position, v-position)
            gs = np.arange(NG)
            for j in range(len(W)):
                al += g[:, gs | alph(W[:j]), W[j]]
                be += g[W[j], gs | alph(W[j + 1:]), :]
            M = g[:, self.OR | alph(W), :]       # (a, G, G', b)
            return const, al, be, M

        cl, al, bl, Ml = parts(L)
        cr, ar, br, Mr = parts(R)
        M = (Ml - Mr).reshape(NP_, NP_)          # rows (a,G), cols (G',b)
        a_u = self.P @ (al - ar).reshape(-1)
        b_v = self.Q @ (bl - br).reshape(-1)
        inter = (self.P @ M) @ self.Q.T
        return (cl - cr) + a_u[:, None] + b_v[None, :] + np.asarray(inter)


def row_of(rule, u, v):
    d = stats(u + enc(RULES[rule][0]) + v)
    d.subtract(stats(u + enc(RULES[rule][1]) + v))
    return {var_index(k): x for k, x in d.items() if x}


def run(strict, maxlen=3, rounds=60, per_round=400, strict_everywhere=True, verbose=True, seed_len=1):
    orc = Oracle(maxlen)
    mr, mc, mv, nmoeb = moebius_rows()
    work = []
    seen = set()
    seed = [w for w in orc.ctxs if len(w) <= seed_len]
    for ri in range(len(RULES)):
        for u in seed:
            for v in seed:
                work.append((ri, u, v)); seen.add((ri, u, v))
    hist = []
    for it in range(rounds):
        rows, cols, vals = list(mr), list(mc), list(mv)
        n = nmoeb
        for (ri, u, v) in work:
            for k, x in row_of(ri, u, v).items():
                rows.append(n); cols.append(k); vals.append(x)
            if ri == strict and (strict_everywhere or (not u and not v)):
                rows.append(n); cols.append(NVAR); vals.append(-1.0)
            n += 1
        A = csr_matrix((vals, (rows, cols)), shape=(n, NVAR + 1), dtype=float)
        obj = np.zeros(NVAR + 1); obj[-1] = -1.0
        res = linprog(obj, A_ub=-A, b_ub=np.zeros(n), bounds=[(0, 1)] * NVAR + [(0, 1)], method="highs")
        s = res.x[-1]
        hist.append((len(work), float(s)))
        if verbose:
            print("  iter %d rows %d s* = %.6g" % (it, len(work), s), flush=True)
        if s < 1e-9:
            lam = -res.ineqlin.marginals[nmoeb:]
            cert = [(work[i], float(lam[i])) for i in range(len(work)) if lam[i] > 1e-9]
            return {"status": "infeasible", "rows": len(work), "history": hist, "certificate": cert}
        x = res.x[:NVAR]
        cand = []
        for ri in range(len(RULES)):
            val = orc.values(x, ri)
            thr = s if (ri == strict and strict_everywhere) else 0.0
            viol = np.argwhere(val < thr - 1e-7)
            for (iu, iv) in viol:
                cand.append((val[iu, iv] - thr, ri, orc.ctxs[iu], orc.ctxs[iv]))
        cand.sort(key=lambda t: (t[0], len(t[2]) + len(t[3])))
        added = 0
        for (_, ri, u, v) in cand:
            if (ri, u, v) not in seen:
                seen.add((ri, u, v)); work.append((ri, u, v)); added += 1
                if added >= per_round:
                    break
        if not added:
            return {"status": "feasible up to contexts of length %d" % maxlen, "s": float(s),
                    "rows": len(work), "history": hist, "x": x}
    return {"status": "undecided", "rows": len(work), "history": hist}


if __name__ == "__main__":
    strict = int(sys.argv[1])
    maxlen = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    t0 = time.time()
    out = run(strict, maxlen)
    print(RULES[strict], out["status"], "rows", out["rows"], "%.0fs" % (time.time() - t0))
    if "certificate" in out:
        for (ri, u, v), lam in sorted(out["certificate"], key=lambda t: -t[1])[:40]:
            print("   %.4f  %s [%s -> %s] %s" % (lam, "".join(SYM[a] for a in u), RULES[ri][0], RULES[ri][1], "".join(SYM[a] for a in v)))
