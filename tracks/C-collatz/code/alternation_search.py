"""C-R15.  Search for alternating chains and flows of derivations (certificates of
`triangular_no_strict_of_chain`, lean/LogicUnity/TrackC/ProofsAlternation.lean).

For words  p u^k x  the differences  V(p u^k x) - V(p u^k y)  of an upper triangular
interpretation of dimension d cannot alternate in sign over d + 1 consecutive k with the
last sign strict.  A certificate for dimension d is therefore a chain of d + 1 derivations
of alternating direction between  p u^k x  and  p u^k y, k = k0, ..., k0 + d  (k0 is
absorbed in p).  More generally a *flow*: an integer combination c of words  p u^k x_i
(sum of coefficients 0, same p and u) such that at even levels c, at odd levels -c, is a
sum of (source - target) of derivations.

Three searches:

  binary_chains   single pairs of binary words (words are numbers; a derivation between
                  binary words exists iff the target is on the T-orbit of the source);
                  same prefix (suffix pairs) or same suffix (prefix pairs);
  binary_flows    flows among binary suffixes, by linear programming;
  mixed_flows     flows among all suffixes over f, t, 0, 1, 2 of bounded length; edges are
                  the exact reachability of the eleven-rule system (closure by search).

An LP solution only nominates; the one certificate that exists (3, 5, 9, 17, 33) is
kernel-replayed in Lean.  The absence of solutions is EXECUTED evidence within the
stated bounds, for the stated families, and nothing more.

    python3 alternation_search.py            # battery of the tests (about 20 s)
    python3 alternation_search.py --full     # the larger bounds of notes/C-R15.md
    python3 alternation_search.py --levels   # alternation at arbitrary levels (about 1 min)
"""
import itertools
import json
import os
import sys
import time
from collections import defaultdict
from functools import lru_cache

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def strs(maxlen, alphabet="01", minlen=0):
    for n in range(minlen, maxlen + 1):
        for t in itertools.product(alphabet, repeat=n):
            yield "".join(t)


# ---- binary words as numbers -------------------------------------------------------------
@lru_cache(None)
def orbit(n):
    seen = []
    while n != 1:
        n = n >> 1 if n % 2 == 0 else (3 * n + 1) >> 1
        seen.append(n)
    return frozenset(seen)


def number(bits):
    return int("1" + bits, 2)


def best_run(a, b, levels):
    """Longest run of consecutive levels alternating between the bit masks a (x -> y) and
    b (y -> x)."""
    best = (0, None)
    for start in (0, 1):
        run = 0
        for k in range(levels):
            ok = (a >> k) & 1 if (k + start) % 2 == 0 else (b >> k) & 1
            run = run + 1 if ok else 0
            if run > best[0]:
                best = (run, k - run + 1)
    return best


def binary_chains(pl, ul, xl, levels, same="prefix"):
    """All pairs with an alternating run of length >= 4, and the count of pairs by run
    length.  same='prefix': words p u^k x, p u^k y;  same='suffix': p u^k x, q u^k x."""
    counts, long_runs = defaultdict(int), []
    if same == "prefix":
        outer = [(p, u) for p in strs(pl) for u in strs(ul, minlen=1)]
        inner = list(strs(xl))
        word = lambda o, i, k: o[0] + o[1] * k + i
    else:
        outer = [(u, x) for u in strs(ul, minlen=1) for x in strs(xl)]
        inner = list(strs(pl))
        word = lambda o, i, k: i + o[0] * k + o[1]
    for o in outer:
        reach = defaultdict(int)
        for k in range(levels):
            nums = {}
            for i in inner:
                nums.setdefault(number(word(o, i, k)), i)
            for n, i in nums.items():
                for m in orbit(n):
                    j = nums.get(m)
                    if j is not None and j != i:
                        reach[(i, j)] |= 1 << k
        for (i, j), a in reach.items():
            if i < j or (j, i) not in reach:
                r, k0 = best_run(a, reach.get((j, i), 0), levels)
                counts[r] += 1
                if r >= 4:
                    long_runs.append({"fixed": list(o), "pair": [i, j], "from level": k0, "length": r,
                                      "numbers": [[number(word(o, i, k)), number(word(o, j, k))]
                                                  for k in range(k0, k0 + r)]})
    return {"pairs by longest run": dict(sorted(counts.items())), "runs of length >= 4": long_runs}


# ---- flows --------------------------------------------------------------------------------
def solve_flow(n_nodes, edge_levels, signs):
    """edge_levels[l] = list of (a, b, proper): a derivation from node a to node b at level
    l; proper = the two words differ (two nodes can be the same word at some level).
    Find c and flows f_l >= 0 with div f_l = signs[l] * c and total flow 1 on the proper
    edges of the last level.  Returns the support or None."""
    rows, cols, data, edges = [], [], [], []
    for lev, es in enumerate(edge_levels):
        for a, b, proper in es:
            e = len(edges)
            edges.append((lev, a, b, proper))
            rows += [lev * n_nodes + a, lev * n_nodes + b]
            cols += [e, e]
            data += [1.0, -1.0]
    nvar = len(edges)
    if nvar == 0:
        return None
    for lev, sg in enumerate(signs):
        for a in range(n_nodes):
            rows.append(lev * n_nodes + a)
            cols.append(nvar + a)
            data.append(-float(sg))
    last = len(signs) * n_nodes
    for e, (lev, a, b, proper) in enumerate(edges):
        if lev == len(signs) - 1 and proper:
            rows.append(last)
            cols.append(e)
            data.append(1.0)
    if not any(r == last for r in rows):
        return None
    A = coo_matrix((data, (rows, cols)), shape=(last + 1, nvar + n_nodes)).tocsr()
    rhs = np.zeros(last + 1)
    rhs[last] = 1
    res = linprog([1.0] * nvar + [0.0] * n_nodes, A_eq=A, b_eq=rhs,
                  bounds=[(0, None)] * nvar + [(None, None)] * n_nodes, method="highs")
    if res.status != 0:
        return None
    return [(edges[e], float(res.x[e])) for e in range(nvar) if res.x[e] > 1e-8]


def binary_levels(nodes, u, levels):
    """nodes: list of (prefix, suffix) bit strings."""
    out = []
    for k in range(levels):
        num = [number(p + u * k + x) for p, x in nodes]
        look = defaultdict(list)
        for j, n in enumerate(num):
            look[n].append(j)
        es = []
        for a, n in enumerate(num):
            targets = {b for m in orbit(n) for b in look.get(m, ())} | set(look[n])
            targets.discard(a)
            es += [(a, b, num[b] != n) for b in targets]
        out.append(es)
    return out


RULES = {"f0": "0f", "f1": "0t", "f2": "1f", "t0": "1t", "t1": "2f", "t2": "2t"}


def successors(w):
    """One step of the eleven rules on the word between the markers."""
    out = []
    if w.endswith("f"):
        out.append(w[:-1])
    if w.endswith("t"):
        out.append(w[:-1] + "2")
    if w[:1] in "012" and w:
        out.append({"0": "t", "1": "ff", "2": "ft"}[w[0]] + w[1:])
    for i in range(len(w) - 1):
        r = RULES.get(w[i:i + 2])
        if r:
            out.append(w[:i] + r + w[i + 2:])
    return out


def reachable(w, cap=400000):
    seen, stack = {w}, [w]
    while stack:
        for y in successors(stack.pop()):
            if y not in seen:
                seen.add(y)
                stack.append(y)
                if len(seen) > cap:
                    return None
    return seen


def mixed_levels(p, u, xs, levels):
    out, capped = [], 0
    for k in range(levels):
        target = {p + u * k + x: j for j, x in enumerate(xs)}
        es = []
        for a, x in enumerate(xs):
            r = reachable(p + u * k + x)
            if r is None:
                capped += 1
                continue
            es += [(a, target[w], True) for w in r if w in target and target[w] != a]
        out.append(es)
    return out, capped


def best_subsequence(a, b, levels):
    """Longest alternating subsequence of levels (not necessarily consecutive)."""
    best = (0, None)
    for start in (0, 1):
        want, ks = start, []
        for k in range(levels):
            if ((a if want == 0 else b) >> k) & 1:
                ks.append(k)
                want ^= 1
        if len(ks) > best[0]:
            best = (len(ks), ks)
    return best


def binary_subsequences(pl, us, xl, levels):
    """Pairs of binary suffixes behind p u^k with an alternating subsequence of levels of
    length >= 4 (certificates of `triangular_alternation_levels`)."""
    counts, long_runs = defaultdict(int), []
    for p in strs(pl):
        for u in us:
            reach = defaultdict(int)
            for k in range(levels):
                nums = {}
                for x in strs(xl):
                    nums.setdefault(number(p + u * k + x), x)
                for n, x in nums.items():
                    for m in orbit(n):
                        y = nums.get(m)
                        if y is not None and y != x:
                            reach[(x, y)] |= 1 << k
            for (x, y), a in reach.items():
                if x < y or (y, x) not in reach:
                    r, ks = best_subsequence(a, reach.get((y, x), 0), levels)
                    counts[r] += 1
                    if r >= 4:
                        long_runs.append({"p": p, "u": u, "pair": [x, y], "levels": ks,
                                          "numbers": [[number(p + u * k + x), number(p + u * k + y)]
                                                      for k in ks]})
    return {"pairs by longest alternating subsequence": dict(sorted(counts.items())),
            "subsequences of length >= 4": long_runs}


def flow_subsets(n_nodes, levels_edges, size):
    """Level subsets of the given size that carry an alternating flow."""
    found = []
    for ks in itertools.combinations(range(len(levels_edges)), size):
        if solve_flow(n_nodes, [levels_edges[k] for k in ks], [(-1) ** i for i in range(size)]):
            found.append(list(ks))
    return found


def residual_patterns(nlev=10, n_samples=600, seed=2):
    """Four-level sign patterns that are impossible for sequences A rho^k + B mu^k +
    C (-nu)^k throughout the residual region of C-R14 (rho > mu > 0, 0 < nu <= rho,
    rho mu < nu (rho + mu), i.e. s < 0, d < 0).  Decided by exact arithmetic on sampled
    points of the region: a level set is kept if the signs of the linear dependency among
    the four vectors (rho^k, mu^k, (-nu)^k) are the same at all samples.  Sampling is
    evidence, not proof; the consecutive sets and the sets of one parity are proved
    (C-R14), and (a, a+1, a+3, a+4) by hand (C-R15)."""
    import random
    from fractions import Fraction as Fr
    rnd = random.Random(seed)
    pts = []
    while len(pts) < n_samples:
        rho, mu, nu = (Fr(rnd.randint(1, 80), rnd.randint(1, 20)) for _ in range(3))
        if mu < rho and nu <= rho and rho * mu < nu * (rho + mu):
            pts.append((rho, mu, nu))
    pts += [(Fr(2), Fr(1, 1000), Fr(2)), (Fr(2), Fr(1, 1000), Fr(1, 500)), (Fr(5), Fr(4999, 1000), Fr(5)),
            (Fr(5), Fr(4999, 1000), Fr(2501, 1000)), (Fr(1), Fr(1, 2), Fr(999, 1000)),
            (Fr(1), Fr(1, 2), Fr(334, 1000)), (Fr(1), Fr(999, 1000), Fr(501, 1000)),
            (Fr(100), Fr(1), Fr(100)), (Fr(100), Fr(1), Fr(991, 1000))]

    def det3(a, b, c):
        return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
                + a[2] * (b[0] * c[1] - b[1] * c[0]))

    out = {}
    for ks in itertools.combinations(range(nlev), 4):
        pats = set()
        for rho, mu, nu in pts:
            v = [[rho ** k, mu ** k, (-nu) ** k] for k in ks]
            c = [(-1) ** i * det3(*[v[j] for j in range(4) if j != i]) for i in range(4)]
            sg = tuple((x > 0) - (x < 0) for x in c)
            if 0 in sg:
                continue
            pats.add(sg if sg[-1] > 0 else tuple(-x for x in sg))
            if len(pats) > 1:
                break
        if len(pats) == 1:
            out[ks] = list(pats.pop())
    return out


def residual_search(patterns, xl_binary=7, pl=3, xl_mixed=3):
    """Comparisons (binary) and flows (mixed suffixes, exact) along f with one of the
    patterns of `residual_patterns`."""
    nlev = 1 + max(k for ks in patterns for k in ks)
    singles = []
    for p in strs(pl):
        reach = defaultdict(int)
        for k in range(nlev):
            nums = {}
            for x in strs(xl_binary):
                nums.setdefault(number(p + "0" * k + x), x)
            for n, x in nums.items():
                for m in orbit(n):
                    y = nums.get(m)
                    if y is not None and y != x:
                        reach[(x, y)] |= 1 << k
        for (x, y), a in reach.items():
            b = reach.get((y, x), 0)
            for ks, sg in patterns.items():
                for flip in (1, -1):
                    if all(((a if flip * si > 0 else b) >> k) & 1 for k, si in zip(ks, sg)):
                        singles.append([p, x, y, list(ks), flip])
    xs = list(strs(xl_mixed, alphabet="ft012"))
    lev, capped = mixed_levels("", "f", xs, nlev)
    flows = [list(ks) for ks, sg in patterns.items()
             if solve_flow(len(xs), [lev[k] for k in ks], sg)]
    return {"patterns": {" ".join(map(str, ks)): sg for ks, sg in patterns.items()},
            "binary comparisons (|p|, |x|)": [pl, xl_binary], "binary hits": singles,
            "mixed suffixes |x| <=": xl_mixed, "searches cut off": capped, "flows found at": flows}


def levels_battery():
    """Certificates at arbitrary levels (not only consecutive ones)."""
    t0 = time.time()
    out = {"what": "alternation at arbitrary levels k_0 < k_1 < ... (C-R15)"}
    out["binary subsequences, u = f"] = {"bounds (|p|, |x|, levels)": [4, 7, 24],
                                         **binary_subsequences(4, ["0"], 7, 24)}
    us = [u for u in strs(3, minlen=1) if u != "0"]
    out["binary subsequences, other u"] = {"bounds (|p|, |x|, levels)": [3, 6, 12], "u": us,
                                           **binary_subsequences(3, us, 6, 12)}
    mixed = []
    for u in ["f", "t", "ff"]:
        xs = list(strs(3, alphabet="ft012"))
        lev, capped = mixed_levels("", u, xs, 8)
        mixed.append({"u": u, "|x| <=": 3, "levels": 8, "searches cut off": capped,
                      "level sets with an alternating flow, size 4": flow_subsets(len(xs), lev, 4),
                      "level sets with an alternating flow, size 5": flow_subsets(len(xs), lev, 5)})
    out["mixed flows at level subsets"] = mixed
    out["general dimension 3, residual region"] = residual_search(residual_patterns())
    out["seconds"] = round(time.time() - t0, 1)
    return out


PATTERNS = {
    "alternating, 4 levels": [1, -1, 1, -1],
    "alternating, 5 levels": [1, -1, 1, -1, 1],
    "alternating, 6 levels": [1, -1, 1, -1, 1, -1],
    "+ - - +": [1, -1, -1, 1],
}


def flow_report(n_nodes, levels_edges, names):
    rep = {}
    for name in names:
        signs = PATTERNS[name]
        found = []
        for k0 in range(len(levels_edges) - len(signs) + 1):
            if solve_flow(n_nodes, levels_edges[k0:k0 + len(signs)], signs):
                found.append(k0)
        rep[name] = found
    return rep


def battery(full=False):
    t0 = time.time()
    out = {"what": "alternating chains and flows of derivations between words p u^k x (C-R15)"}
    b = (4, 3, 7, 11) if full else (3, 2, 5, 9)
    out["binary chains, same prefix"] = {"bounds (|p|, |u|, |x|, levels)": list(b),
                                         **binary_chains(*b, same="prefix")}
    b = (7, 3, 4, 11) if full else (5, 2, 3, 9)
    out["binary chains, same suffix"] = {"bounds (|p|, |u|, |x|, levels)": list(b),
                                         **binary_chains(*b, same="suffix")}
    # flows among binary suffixes, same prefix
    pl, xl, us = (4, 8, list(strs(3, minlen=1)) + ["0000"]) if full else (2, 6, list(strs(2, minlen=1)))
    hits = defaultdict(list)
    for p in strs(pl):
        for u in us:
            nodes = [(p, x) for x in strs(xl)]
            lev = binary_levels(nodes, u, 6)
            for name, ks in flow_report(len(nodes), lev, ["alternating, 4 levels", "alternating, 5 levels",
                                                         "+ - - +"]).items():
                if ks and (name != "+ - - +" or u == "0"):
                    hits[name].append([p, u, ks])
    out["binary flows, same prefix"] = {"bounds (|p|, |x|)": [pl, xl], "u": us, "levels": 6,
                                        "solutions (p, u, first levels)": dict(hits)}
    # flows among binary words with different prefixes (one more level is needed)
    pl, xl = (3, 5) if full else (2, 4)
    nodes = [(p, x) for p in strs(pl) for x in strs(xl)]
    hits = {}
    for u in ["0", "1", "00", "01", "10", "11", "0000"]:
        lev = binary_levels(nodes, u, 7)
        hits[u] = flow_report(len(nodes), lev, ["alternating, 5 levels", "alternating, 6 levels"])
    out["binary flows, all prefixes"] = {"bounds (|p|, |x|)": [pl, xl], "levels": 7,
                                         "solutions by u (first levels)": hits}
    # exact flows among mixed suffixes
    cases = ([("", u, 4) for u in ["f", "t", "ff", "ft", "tf", "tt", "0", "1", "2"]] +
             [(p, u, 3) for p in ["f", "t"] for u in ["f", "ff", "t"]]) if full else \
            [("", "f", 3), ("", "ff", 3), ("", "t", 3)]
    mixed = []
    for p, u, xl in cases:
        xs = list(strs(xl, alphabet="ft012"))
        nlev = 6 if full else 7
        lev, capped = mixed_levels(p, u, xs, nlev)
        mixed.append({"p": p, "u": u, "|x| <=": xl, "suffixes": len(xs), "levels": nlev,
                      "edges per level": [len(e) for e in lev], "searches cut off": capped,
                      "solutions (first levels)": flow_report(len(xs), lev, list(PATTERNS))})
    out["mixed flows, same prefix"] = mixed
    out["seconds"] = round(time.time() - t0, 1)
    return out


if __name__ == "__main__" and "--levels" in sys.argv:
    res = levels_battery()
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "..", "results", "alternation_levels.json"), "w") as fh:
        json.dump(res, fh, indent=1)
    print(json.dumps(res, indent=1)[:6000])
    sys.exit(0)

if __name__ == "__main__":
    full = "--full" in sys.argv
    res = battery(full)
    here = os.path.dirname(os.path.abspath(__file__))
    name = "alternation_search_full.json" if full else "alternation_search.json"
    with open(os.path.join(here, "..", "results", name), "w") as fh:
        json.dump(res, fh, indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != "mixed flows, same prefix"}, indent=1)[:3000])
    for m in res["mixed flows, same prefix"]:
        print(m["p"], m["u"], m["edges per level"], m["searches cut off"], m["solutions (first levels)"])
