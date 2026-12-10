"""C-R06.  Orbit certificates against potentials of bounded jump number.

K_d is the cone of potentials  V = sum of c_m * N_m,  c_m >= 0, over monomials
m = (a_1, A_1, a_2, ..., A_(k-1), a_k) with k <= d, where N_m(w) counts the position tuples
p_1 < ... < p_k of w with w[p_i] = a_i and every letter strictly between p_i and p_(i+1)
in the set A_i.  The corner entry of an upper triangular interpretation of dimension d with
non-negative entries and diagonal in {0, 1} (first and last diagonal entries 1) lies in K_d.

A *certificate of degree d* is a pair of strings s, e with
    (i)  a derivation  <s>  ->+  <e>  in the Collatz system T, and
    (ii) N_m(<e>) >= N_m(<s>) for every monomial m of degree <= d.
Then every V in K_d that does not increase under the rules is constant along every
derivation from <s> to <e>: no rule applied on such a derivation can decrease V.  So T has
no termination proof (by removal of any of those rules) with potentials in K_d.

(ii) is checked exactly by enumerating position tuples with their exact gap sets and
comparing the counts on every up-set.
"""
from __future__ import annotations

import itertools
import json
import sys
from collections import Counter, defaultdict

from rewriting import RULES, value


def succ(w):
    for i, (l, r) in enumerate(RULES):
        k = w.find(l)
        while k >= 0:
            yield i, w[:k] + r + w[k + len(l):]
            k = w.find(l, k + 1)


def reach(start, cap=10 ** 6):
    """All strings derivable from start (breadth first).  Returns (set, complete?)."""
    seen = {start}
    frontier = [start]
    while frontier and len(seen) < cap:
        nxt = []
        for w in frontier:
            for _, v in succ(w):
                if v not in seen:
                    seen.add(v)
                    nxt.append(v)
        frontier = nxt
    return seen, not frontier


def tuples_profile(w, d):
    """Counter over (letters, exact gap sets) for all position tuples of size 1..d."""
    out = Counter()
    n = len(w)
    for k in range(1, d + 1):
        for pos in itertools.combinations(range(n), k):
            letters = tuple(w[p] for p in pos)
            gaps = tuple(frozenset(w[pos[i] + 1:pos[i + 1]]) for i in range(k - 1))
            out[(letters, gaps)] += 1
    return out


def dominates(e, s, d):
    """N_m(e) >= N_m(s) for every monomial of degree <= d (strings include the markers)."""
    alphabet = sorted(set(e) | set(s))
    subsets = [frozenset(c) for r in range(len(alphabet) + 1) for c in itertools.combinations(alphabet, r)]
    pe, ps = tuples_profile(e, d), tuples_profile(s, d)
    by_letters_s, by_letters_e = defaultdict(list), defaultdict(list)
    for (letters, gaps), c in ps.items():
        by_letters_s[letters].append((gaps, c))
    for (letters, gaps), c in pe.items():
        by_letters_e[letters].append((gaps, c))
    for letters, items in by_letters_s.items():
        k = len(letters)
        others = by_letters_e.get(letters, [])
        for A in itertools.product(subsets, repeat=k - 1):
            ns = sum(c for gaps, c in items if all(g <= a for g, a in zip(gaps, A)))
            if not ns:
                continue
            ne = sum(c for gaps, c in others if all(g <= a for g, a in zip(gaps, A)))
            if ne < ns:
                return False
    return True


def rules_on_paths(s, e, cap=10 ** 6):
    """Rules applied on some derivation from s to e, and one shortest derivation."""
    seen, complete = reach(s, cap)
    assert e in seen
    # backward reachability to e inside `seen`
    pred = defaultdict(list)
    for w in seen:
        for i, v in succ(w):
            pred[v].append((i, w))
    back = {e}
    stack = [e]
    while stack:
        v = stack.pop()
        for i, w in pred[v]:
            if w not in back:
                back.add(w)
                stack.append(w)
    used = set()
    for w in back:
        for i, v in succ(w):
            if v in back:
                used.add(i)
    # one shortest derivation
    parent = {s: None}
    frontier = [s]
    while e not in parent:
        nxt = []
        for w in frontier:
            for i, v in succ(w):
                if v in back and v not in parent:
                    parent[v] = (w, i)
                    nxt.append(v)
        frontier = nxt
    path = [e]
    while parent[path[-1]] is not None:
        path.append(parent[path[-1]][0])
    return sorted(used), path[::-1], len(back)


def search(d, lengths, cap=300000, alphabet="ft012", limit=1, log=None):
    """Strings s (over `alphabet`) with a derivable e dominating in degree d."""
    found = []
    for n in lengths:
        for tup in itertools.product(alphabet, repeat=n):
            s = "".join(tup)
            S = "<" + s + ">"
            seen, complete = reach(S, cap)
            A = set(S)
            cs = Counter(S)
            h = min(d, len(S))
            for e in seen:
                if len(e) <= len(S) or not set(e) <= A or e[:h] != S[:h] or e[-h:] != S[-h:]:
                    continue
                ce = Counter(e)
                if any(ce[a] < c for a, c in cs.items()):
                    continue
                if dominates(e, S, d):
                    found.append((s, e[1:-1]))
                    if log:
                        log(s, e[1:-1])
                    if len(found) >= limit:
                        return found
    return found


def primitive(x):
    return not any(len(x) % k == 0 and x == x[:k] * (len(x) // k) for k in range(1, len(x)))


def pump_search(d, max_side=2, max_x=2, extra=(0, 1), jmax=8, cap=200000, alphabet="ft012", limit=None):
    """Pumped certificates of degree d:  <p x^n q>  ->+  <p x^(n+j) q>  with n >= d-1, j >= 1.
    By the pumping lemma (notes/C-R06.md) these dominate in every degree <= n + 1."""
    found = []
    sides = [""]
    for k in range(1, max_side + 1):
        sides += ["".join(t) for t in itertools.product(alphabet, repeat=k)]
    xs = [x for k in range(1, max_x + 1) for x in ("".join(t) for t in itertools.product(alphabet, repeat=k))
          if primitive(x)]
    done = set()
    for x in xs:
        for p in sides:
            for q in sides:
                if p.endswith(x) or q.startswith(x):
                    continue                      # keep the block maximal on both sides
                for n in (d - 1 + a for a in extra):
                    if n < 1:
                        continue
                    s = p + x * n + q
                    if s in done:
                        continue
                    done.add(s)
                    seen, complete = reach("<" + s + ">", cap)
                    for j in range(1, jmax + 1):
                        e = p + x * (n + j) + q
                        if "<" + e + ">" in seen:
                            found.append({"p": p, "x": x, "q": q, "n": n, "to": n + j,
                                          "from_value": value("<" + s + ">"), "to_value": value("<" + e + ">")})
                            if limit and len(found) >= limit:
                                return found
    return found


def cycle_search(d, max_side=2, max_x=1, extra=(0, 1), jmax=8, cap=200000, alphabet="ft012", log=None):
    """Certificates made of several derivations.  Nodes: strings p x^n q with n >= d-1.
    Edge s -> s' when some pump-up p' x'^(n'+j) q' of s' (j >= 1) is derivable from s.  A
    cycle s_1 -> s_2 -> ... -> s_1 is a certificate of degree d: along it every potential
    in K_d that never increases returns to at least its starting value.  A loop is a
    single-orbit certificate."""
    sides = [""]
    for k in range(1, max_side + 1):
        sides += ["".join(t) for t in itertools.product(alphabet, repeat=k)]
    xs = [x for k in range(1, max_x + 1) for x in ("".join(t) for t in itertools.product(alphabet, repeat=k))
          if primitive(x)]
    nodes, ups = [], defaultdict(set)
    for x in xs:
        for p in sides:
            for q in sides:
                if p.endswith(x) or q.startswith(x):
                    continue
                for n in (d - 1 + a for a in extra):
                    if n >= 1:
                        s = p + x * n + q
                        nodes.append(s)
                        for j in range(1, jmax + 1):
                            ups["<" + p + x * (n + j) + q + ">"].add(s)
    nodes = sorted(set(nodes))
    edges = defaultdict(set)
    for idx, s in enumerate(nodes):
        seen, complete = reach("<" + s + ">", cap)
        for e in seen:
            if e in ups:
                edges[s] |= ups[e]
        if log and idx % 200 == 0:
            log(idx, len(nodes), sum(len(v) for v in edges.values()))
    # nodes on cycles: iteratively remove nodes without outgoing or without incoming edges
    alive = set(edges)
    changed = True
    while changed:
        changed = False
        incoming = set()
        for s in alive:
            incoming |= edges[s] & alive
        for s in list(alive):
            if not (edges[s] & alive) or s not in incoming:
                alive.discard(s)
                changed = True
    return {"nodes": len(nodes), "edges": sum(len(v) for v in edges.values()),
            "on_cycles": sorted(alive), "edges_among": {s: sorted(edges[s] & alive) for s in sorted(alive)}}


def cycle_search_mod(nmin, c, nmax, max_side=2, xs=("f", "t", "0", "1", "2"), kmax=2, cap=200000,
                     alphabet="ft012", log=None):
    """As cycle_search, for general natural matrix interpretations: nodes p x^n q with
    nmin <= n <= nmax; edge s -> s' when p' x'^(n' + c*k) q' (k >= 1) is derivable from s."""
    sides = [""]
    for k in range(1, max_side + 1):
        sides += ["".join(t) for t in itertools.product(alphabet, repeat=k)]
    nodes, ups = [], defaultdict(set)
    for x in xs:
        for p in sides:
            for q in sides:
                if p.endswith(x) or q.startswith(x):
                    continue
                for n in range(nmin, nmax + 1):
                    s = (p, x, q, n)
                    nodes.append(s)
                    for k in range(1, kmax + 1):
                        ups["<" + p + x * (n + c * k) + q + ">"].add(s)
    edges = defaultdict(set)
    for idx, s in enumerate(nodes):
        p, x, q, n = s
        seen, complete = reach("<" + p + x * n + q + ">", cap)
        for e in seen:
            if e in ups:
                edges[s] |= ups[e]
        if log and idx % 300 == 0:
            log(idx, len(nodes), sum(len(v) for v in edges.values()))
    alive = set(edges)
    changed = True
    while changed:
        changed = False
        incoming = set()
        for s in alive:
            incoming |= edges[s] & alive
        for s in list(alive):
            if not (edges[s] & alive) or s not in incoming:
                alive.discard(s)
                changed = True
    return {"nodes": len(nodes), "edges": sum(len(v) for v in edges.values()),
            "loops": sorted(s for s in edges if s in edges[s]),
            "on_cycles": sorted(alive), "edges_among": {repr(s): sorted(edges[s] & alive) for s in sorted(alive)}}


def embeds(s, e):
    """s is a scattered subword of e."""
    it = iter(e)
    return all(ch in it for ch in s)


def lcm_upto(k):
    import math
    out = 1
    for i in range(1, k + 1):
        out = out * i // math.gcd(out, i)
    return out


def natural_dimension(cert):
    """Largest d for which the pumped pair (p, x, q, n, n2) is a certificate against all
    natural matrix interpretations of dimension <= d: n >= d - 1 and lcm(1..d-1) | n2 - n
    (general pumping lemma, notes/C-R07.md)."""
    p, x, q, n, n2 = cert
    d = 0
    while n >= d and (n2 - n) % lcm_upto(d) == 0:      # test d + 1
        d += 1
    return d


def matrix_pumping_check(trials=3000, seed=5):
    """A^(n+c) >= A^n entrywise for homogenized natural matrices with first entry >= 1,
    c = lcm(1..d-1), n >= d-1.  Random test; returns (tests, failures)."""
    import random
    random.seed(seed)
    tests = fails = 0
    for _ in range(trials):
        d = random.choice((1, 2, 3, 4))
        N = d + 1
        A = [[random.choice((0, 0, 0, 1, 1, 2)) for _ in range(N)] for _ in range(d)] + [[0] * d + [1]]
        A[0][0] = random.choice((1, 1, 2))
        c = lcm_upto(d - 1)

        def mul(X, Y):
            return [[sum(X[i][k] * Y[k][j] for k in range(N)) for j in range(N)] for i in range(N)]
        P = [[[int(i == j) for j in range(N)] for i in range(N)]]
        for n in range(1, d + 2 * c + 3):
            P.append(mul(P[-1], A))
        for n in range(max(d - 1, 0), d + c + 2):
            tests += 1
            fails += any(P[n + c][i][j] < P[n][i][j] for i in range(N) for j in range(N))
    return tests, fails


# ---- certificates found by the searches above (p, x, q, n, n') --------------------------
CERTS = [
    ("", "f", "1", 1, 2),        # 7 -> 13
    ("2", "02", "", 1, 2),       # 47 -> 425
    ("t", "1", "", 2, 4),        # 31 -> 283
    ("t", "f", "1", 3, 6),       # 73 -> 577
    ("t", "f", "1", 4, 6),       # 145 -> 577
    ("t", "f", "2", 5, 7),       # 290 -> 1154
    ("", "f", "tt", 6, 9),       # 259 -> 2051
    ("", "f", "tt", 7, 9),       # 515 -> 2051
]


def verify(cert, brute_degree=None):
    p, x, q, n, n2 = cert
    s, e = "<" + p + x * n + q + ">", "<" + p + x * n2 + q + ">"
    used, path, nback = rules_on_paths(s, e)
    # replay the derivation independently
    for a, b in zip(path, path[1:]):
        assert b in {v for _, v in succ(a)}
    out = {"from": s, "to": e, "values": [value(s), value(e)], "degree": n + 1,
           "rules_used": len(used), "rules_missing": [RULES[i][0] + "->" + RULES[i][1] for i in range(len(RULES)) if i not in used],
           "shortest_derivation_steps": len(path) - 1, "strings_between": nback}
    if brute_degree:
        k = min(brute_degree, n + 1)
        out["domination_by_enumeration_degree_%d" % k] = dominates(e, s, k)
        out["domination_fails_at_degree_%d" % (n + 2)] = (not dominates(e, s, n + 2)) if n + 2 <= brute_degree else None
    return out


def necklace_chains(N=6):
    """The derivations used in Theorem G."""
    out = {}
    for name, s, e in (("(f1)^N", "f1" * N, "0121" + "f1" * (N - 4) + "fftt"),
                       ("(f0)^N", "f0" * N, "0" + "f0" * (N - 1) + "f"),
                       ("(t2)^N", "t2" * N, "2" + "t2" * (N - 1) + "t")):
        seen, complete = reach(s)
        out[name] = {"to": e, "derivable": e in seen, "search_complete": complete}
    return out


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "search":
        d = int(sys.argv[2])
        for c in pump_search(d, max_side=1, max_x=1, extra=(0,), jmax=12):
            print(c)
        sys.exit()
    out = {"what": "orbit certificates against potentials of bounded jump number",
           "certificates": [verify(c, brute_degree=4) for c in CERTS],
           "necklace derivations (Theorem G)": necklace_chains(),
           "self-embedding (Theorem S)": {"from": "<202>", "to": "<20202>", "embeds": embeds("<202>", "<20202>"),
                                           "values": [value("<202>"), value("<20202>")]},
           "general pumping lemma, random test (tests, failures)": matrix_pumping_check(),
           "natural matrix interpretations: dimension excluded by each certificate":
               {"<%s%s%s> -> n=%d..%d" % (c[0], c[1] + "^n", c[2], c[3], c[4]): natural_dimension(c) for c in CERTS},
           "narrow search (sides <= 1, single-letter blocks), number of pumped pairs with n = d-1":
               {d: len(pump_search(d, max_side=1, max_x=1, extra=(0,), jmax=12)) for d in range(2, 9)}}
    json.dump(out, sys.stdout, indent=1)
    print()
