"""U4-cycles step 2: search for a cycle of pumped pairs (dimension-4 shape: n >= 3, 6 | c).

Reuses affine / words / blocks / confirm from lanes/claudep/U3-theoremN/pump4_search.py
and value from tracks/C-collatz/code/rewriting.py.

THE VALUE GRAPH.  A node is (p, u, n, c, q) with source string <p u^n q> (value x) and
target string <p u^(n+c) q> (value y > x).  Every auxiliary rule preserves the value of a
string and each dynamic rule applies the Collatz map T, so a derivation
src(A) ->* tgt(B) forces y_B onto the T-trajectory of x_A (x_A itself included: an edge may
use auxiliary rules only, or be empty).  Call that a value edge A -> B.  A cycle of pumped
pairs is a cycle of value edges.  This is a necessary condition, exact, with no cap.

STAGE 1 (climbing hits).  Let G = min over all nodes of floor(y / x).  Round a cycle
prod y_{i+1} / x_i = prod y_i / x_i >= G^k, so some edge has y_{i+1} >= G * x_i.  Stage 1
lists every pair (start value x, target value y) of the family with y on the trajectory
of x and y >= G * x.  If there is none, the family contains no cycle of any length.

STAGE 2 (only if stage 1 finds hits).  Every cycle passes through a climbing hit A -> B and
then stays inside the forward closure of B under value edges.  Stage 2 builds that closure
explicitly and peels it; what remains is non-empty iff the family has a value cycle.

Value cycles are then decoded to strings and each edge is replayed by confirm() (BFS).

Targets of value >= 2^61 are not stored: every trajectory value met is asserted < 2^60, so
they cannot be hit.  The negative therefore covers them too.

Modes:  validate   dimension-3 shape on a small family, compared with a naive
                   pure-Python computation; must rediscover <t11> -> <t1111>.
        run NAME [seconds]   the budgeted dimension-4 search (families in FAMILIES[NAME]).
"""
from __future__ import annotations

import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "U3-theoremN"))
from pump4_search import affine, words, blocks, confirm  # noqa: E402
from rewriting import value  # noqa: E402  (path added by pump4_search)

LIM = float(2 ** 61)
I64 = np.int64


def aff_arrays(ws):
    ab = [affine(w) for w in ws]
    return (np.array([t[0] for t in ab], dtype=I64), np.array([t[1] for t in ab], dtype=I64))


class Single:
    """Nodes <p u^n q> -> <p u^(n+c) q>."""

    def __init__(self, name, us, P, Q, ns, cs):
        self.name, self.us, self.P, self.Q, self.ns, self.cs = name, us, P, Q, list(ns), list(cs)

    def count(self):
        return len(self.us) * len(self.P) * len(self.Q) * len(self.ns) * len(self.cs)

    def chunks(self):
        aP, bP = aff_arrays(self.P)
        aQ, bQ = aff_arrays(self.Q)
        aQf, bQf = aQ.astype(float), bQ.astype(float)
        base = aP + bP
        mmax = max(self.ns) + max(self.cs)
        for u in self.us:
            au, bu = affine(u)
            Yi, Yf = [base], [base.astype(float)]
            for _ in range(mmax):
                Yi.append(Yi[-1] * au + bu)          # int64, wraps when huge (masked below)
                Yf.append(Yf[-1] * au + bu)
            for n in self.ns:
                x = (Yi[n][:, None] * aQ + bQ).ravel()
                assert (Yf[n][:, None] * aQf + bQf).max() < LIM
                tg = []
                for c in self.cs:
                    y = (Yi[n + c][:, None] * aQ + bQ).ravel()
                    yf = (Yf[n + c][:, None] * aQf + bQf).ravel()
                    tg.append((c, y, yf < LIM))
                yield x, tg, (u, n)

    def describe(self, key, c, i):
        u, n = key
        p, q = self.P[i // len(self.Q)], self.Q[i % len(self.Q)]
        return {"family": self.name, "src": "<" + p + u * n + q + ">",
                "tgt": "<" + p + u * (n + c) + q + ">", "p": p, "u": u, "q": q, "n": n, "c": c}


class Double:
    """Nodes <p u^n q v^m r> -> <p u^(n+c) q v^(m+c') r>, (c, c') != (0, 0).

    A value edge of this kind is the composite of two single pumps (TheoremNCycle.lean,
    pumpCycle_two_of_double), or one single pump with a long side when c or c' is 0.
    """

    def __init__(self, name, us, vs, P, Q, R, ns, ms, cs):
        self.name, self.us, self.vs, self.P, self.Q, self.R = name, us, vs, P, Q, R
        self.ns, self.ms, self.cs = list(ns), list(ms), list(cs)
        self.cc = [(c, c2) for c in self.cs for c2 in self.cs if (c, c2) != (0, 0)]

    def count(self):
        return (len(self.us) * len(self.vs) * len(self.P) * len(self.Q) * len(self.R)
                * len(self.ns) * len(self.ms) * len(self.cc))

    def chunks(self):
        aP, bP = aff_arrays(self.P)
        aQ, bQ = aff_arrays(self.Q)
        aR, bR = aff_arrays(self.R)
        aQf, bQf, aRf, bRf = aQ.astype(float), bQ.astype(float), aR.astype(float), bR.astype(float)
        base = aP + bP
        need_a = sorted({n + c for n in self.ns for c in self.cs})
        need_b = sorted({m + c for m in self.ms for c in self.cs})
        for u in self.us:
            au, bu = affine(u)
            Yi, Yf = [base], [base.astype(float)]
            for _ in range(max(need_a)):
                Yi.append(Yi[-1] * au + bu)
                Yf.append(Yf[-1] * au + bu)
            for v in self.vs:
                av, bv = affine(v)
                V = {}
                for a in need_a:
                    W = Yi[a][:, None] * aQ + bQ
                    Wf = Yf[a][:, None] * aQf + bQf
                    for b in range(max(need_b) + 1):
                        if b in need_b:
                            V[a, b] = ((W[:, :, None] * aR + bR).ravel(),
                                       (Wf[:, :, None] * aRf + bRf).ravel())
                        W = W * av + bv
                        Wf = Wf * av + bv
                for n in self.ns:
                    for m in self.ms:
                        x, xf = V[n, m]
                        assert xf.max() < LIM
                        tg = [((c, c2), V[n + c, m + c2][0], V[n + c, m + c2][1] < LIM)
                              for c, c2 in self.cc]
                        yield x, tg, (u, v, n, m)

    def describe(self, key, c, i):
        u, v, n, m = key
        c1, c2 = c
        nq, nr = len(self.Q), len(self.R)
        p, q, r = self.P[i // (nq * nr)], self.Q[(i // nr) % nq], self.R[i % nr]
        return {"family": self.name, "src": "<" + p + u * n + q + v * m + r + ">",
                "tgt": "<" + p + u * (n + c1) + q + v * (m + c2) + r + ">",
                "p": p, "u": u, "q": q, "v": v, "r": r, "n": n, "m": m, "c": c1, "c2": c2}


def collect(fams, log):
    cap = sum(f.count() for f in fams)
    Ty = np.empty(cap, I64)
    Tx = np.empty(cap, I64)
    k = 0
    starts = []
    G = None
    stats = []
    for f in fams:
        t0 = time.monotonic()
        nodes = pairs = stored = 0
        for x, tg, _key in f.chunks():
            nodes += x.size
            starts.append(np.unique(x))
            for _c, y, ok in tg:
                pairs += y.size
                yy, xx = y[ok], x[ok]
                j = yy.size
                if j:
                    Ty[k:k + j] = yy
                    Tx[k:k + j] = xx
                    k += j
                    stored += j
                    g = int((yy // xx).min())
                    G = g if G is None else min(G, g)
        stats.append({"family": f.name, "nodes": nodes, "pairs": pairs,
                      "pairs_below_2^61": stored, "seconds": round(time.monotonic() - t0, 1)})
        log(str(stats[-1]))
    S = np.unique(np.concatenate(starts))
    del starts
    Ty = Ty[:k]
    Tx = Tx[:k]
    order = np.argsort(Ty, kind="stable")
    Ty = Ty[order]
    Tx = Tx[order]
    return S, Ty, Tx, G, stats


def sweep(S, Ty, G, log, chunk=1 << 18):
    """All (x, z): x in S, z on the trajectory of x after >= 1 step, z >= G*x, z in Ty."""
    hits = []
    steps = tested = 0
    zmax = 0
    nT = Ty.size
    assert G >= 2
    t0 = time.monotonic()
    for i in range(0, S.size, chunk):
        x0 = S[i:i + chunk].copy()
        z = x0.copy()
        assert int(x0.max()) * G < 2 ** 60
        thr = x0 * G
        it = 0
        while z.size:
            h = z >> 1
            odd = z & 1
            z += 1
            z *= odd
            z += h                       # even: z/2 ; odd: (3z+1)/2 = z + (z>>1) + 1
            steps += z.size
            m = z >= thr
            if m.any():
                zz = z[m]
                mx = int(zz.max())
                zmax = max(zmax, mx)
                assert mx < 2 ** 60, "trajectory left the exact range"
                tested += zz.size
                pos = np.searchsorted(Ty, zz)
                pos[pos == nT] = nT - 1
                hit = Ty[pos] == zz
                if hit.any():
                    hits += list(zip(x0[m][hit].tolist(), zz[hit].tolist()))
            it += 1
            if it % 4 == 0:
                keep = z > 2             # 1 -> 2 -> 1; neither is a target value
                if not keep.all():
                    z, x0, thr = z[keep], x0[keep], thr[keep]
        if (i // chunk) % 20 == 0:
            log(f"  sweep {i + x0.size}/{S.size} starts, {len(hits)} hits, "
                f"{time.monotonic() - t0:.0f} s")
    return sorted(set(hits)), {"trajectory_steps": steps, "climbing_values_tested": tested,
                               "max_climbing_value": zmax}


def traj(x):
    vals = [x]
    while x != 1:
        x = x >> 1 if not x & 1 else (3 * x + 1) >> 1
        vals.append(x)
    return vals


def make_succ(Ty, Tx):
    def succ(x):
        """value edges out of start value x: {start value x' : target value y used}."""
        arr = np.array([v for v in traj(x) if v < 2 ** 61], dtype=I64)
        lo = np.searchsorted(Ty, arr, "left")
        hi = np.searchsorted(Ty, arr, "right")
        out = {}
        for j in np.nonzero(hi > lo)[0]:
            for xx in set(Tx[lo[j]:hi[j]].tolist()):
                out.setdefault(xx, int(arr[j]))
        return out
    return succ


def cyclic_core(adj):
    """Peel nodes without successors or without predecessors; the rest is non-empty iff
    the graph has a cycle."""
    alive = set(adj)
    changed = True
    while changed:
        changed = False
        has_pred = set()
        dead = []
        for a in alive:
            ok = False
            for b in adj[a]:
                if b in alive:
                    has_pred.add(b)
                    ok = True
            if not ok:
                dead.append(a)
        dead += [a for a in alive if a not in has_pred]
        if dead:
            alive.difference_update(dead)
            changed = True
    return alive


def stage2(hits, Ty, Tx, log, deadline):
    succ = make_succ(Ty, Tx)
    seeds = set()
    for _xa, y in hits:
        lo, hi = np.searchsorted(Ty, y, "left"), np.searchsorted(Ty, y, "right")
        seeds.update(Tx[lo:hi].tolist())
    adj = {}
    frontier = list(seeds)
    while frontier:
        nxt = []
        for x in frontier:
            if x in adj:
                continue
            if time.monotonic() > deadline:
                return None, {"closure_incomplete": True, "closure_size": len(adj)}
            adj[x] = succ(x)
            nxt += [b for b in adj[x] if b not in adj]
        frontier = nxt
    core = cyclic_core(adj)
    info = {"seeds": len(seeds), "closure_size": len(adj),
            "value_edges_in_closure": sum(len(v) for v in adj.values()), "core_size": len(core)}
    log(str(info))
    return {a: {b: y for b, y in adj[a].items() if b in core} for a in core}, info


def shortest_cycles(core, limit=20):
    """One shortest cycle through each core node (BFS), deduplicated by node set."""
    seen, out = set(), []
    for a in sorted(core):
        par = {}
        frontier = [a]
        found = False
        while frontier and not found:
            nxt = []
            for w in frontier:
                for b in core[w]:
                    if b == a:
                        cyc = [w]
                        while cyc[-1] != a:
                            cyc.append(par[cyc[-1]])
                        cyc.reverse()
                        found = True
                        break
                    if b not in par and b != a:
                        par[b] = w
                        nxt.append(b)
                if found:
                    break
            frontier = nxt
        if found and frozenset(cyc) not in seen:
            seen.add(frozenset(cyc))
            out.append(cyc)
            if len(out) >= limit:
                break
    return out


def decode(fams, wanted):
    """All nodes of the families whose (x, y) is in wanted."""
    wx = np.array(sorted({x for x, _ in wanted}), dtype=I64)
    wy = np.array(sorted({y for _, y in wanted}), dtype=I64)
    out = {}
    for f in fams:
        for x, tg, key in f.chunks():
            mx = np.isin(x, wx)
            if not mx.any():
                continue
            for c, y, ok in tg:
                for i in np.nonzero(mx & ok & np.isin(y, wy))[0]:
                    pair = (int(x[i]), int(y[i]))
                    if pair in wanted:
                        d = f.describe(key, c, int(i))
                        assert value(d["src"]) == pair[0] and value(d["tgt"]) == pair[1]
                        out.setdefault(pair, []).append(d)
    return out


def confirm_values(fams, vals, log, deadline, cap=3_000_000, per_edge=60.0):
    """String-level replay on the nodes whose start value is in vals.

    Node graph: N -> N' iff confirm() finds a derivation src(N) ->* tgt(N').  A cycle of
    pumped pairs inside vals is a cycle of this graph whose edges together use all rules.
    """
    wx = np.array(sorted(vals), dtype=I64)
    nodes = []
    for f in fams:
        for x, tg, key in f.chunks():
            mx = np.isin(x, wx)
            if not mx.any():
                continue
            for c, y, ok in tg:
                for i in np.nonzero(mx & ok)[0]:
                    nodes.append((int(x[i]), int(y[i]), f.describe(key, c, int(i))))
    tr = {a: set(traj(a)) for a in vals}
    cache = {}
    adj = {i: {} for i in range(len(nodes))}
    for i, (xa, _ya, da) in enumerate(nodes):
        for j, (_xb, yb, db) in enumerate(nodes):
            if yb not in tr[xa]:
                continue
            key = (da["src"], db["tgt"])
            if key not in cache:
                if key[0] == key[1]:
                    cache[key] = {"status": "found", "rules_used": [], "shortest": [], "per_rule": {}}
                elif time.monotonic() > deadline:
                    cache[key] = {"status": "undecided"}
                else:
                    cache[key] = confirm(key[0], key[1], min(deadline, time.monotonic() + per_edge), cap)
            if cache[key]["status"] == "found":
                adj[i][j] = key
    core = cyclic_core(adj)
    sub = {a: {b: adj[a][b] for b in adj[a] if b in core} for a in core}
    count = {st: sum(1 for r in cache.values() if r["status"] == st)
             for st in ("found", "absent", "undecided")}
    out = {"start_values": sorted(vals)[:200], "nodes": len(nodes), "string_pairs_tested": len(cache),
           "string_pairs": count, "node_core_size": len(core), "cycles": [], "certificates": []}
    for cyc in shortest_cycles(sub, limit=200):
        k = len(cyc)
        keys = [sub[cyc[i]][cyc[(i + 1) % k]] for i in range(k)]
        rules = sorted({r for key in keys for r in cache[key]["rules_used"]})
        rec = {"nodes": [nodes[i][2] for i in cyc], "values": [list(nodes[i][:2]) for i in cyc],
               "rules_used_union": rules, "all_rules": len(rules) == 11,
               "shortest_path_lengths": [len(cache[key]["shortest"]) for key in keys]}
        out["cycles"].append(rec)
        if rec["all_rules"]:
            cert = dict(rec)
            cert["edges"] = [{"from": key[0], "to": key[1], "shortest": cache[key]["shortest"],
                              "per_rule": cache[key]["per_rule"]} for key in keys]
            out["certificates"].append(cert)
    log(f"  replay: {len(nodes)} nodes, string pairs {count}, node core {len(core)}, "
        f"cycles {len(out['cycles'])}, with all rules {len(out['certificates'])}")
    return out


def run(fams, budget, log, name, replay_vals=None):
    start = time.monotonic()
    deadline = start + budget
    out = {"families": [], "budget_seconds": budget}
    S, Ty, Tx, G, stats = collect(fams, log)
    out["families"] = stats
    out["nodes"] = sum(s["nodes"] for s in stats)
    out["pairs"] = sum(s["pairs"] for s in stats)
    out["pairs_stored"] = int(Ty.size)
    out["distinct_start_values"] = int(S.size)
    out["distinct_target_values"] = int(np.unique(Ty).size) if Ty.size < 50_000_000 else None
    out["G"] = G
    out["seconds_collect"] = round(time.monotonic() - start, 1)
    log(f"collected: {out['nodes']} nodes, {out['pairs']} pairs ({Ty.size} stored), "
        f"{S.size} distinct starts, G={G}, {out['seconds_collect']} s")
    t1 = time.monotonic()
    hits, sw = sweep(S, Ty, G, log)
    out.update(sw)
    out["seconds_sweep"] = round(time.monotonic() - t1, 1)
    out["climbing_hits"] = len(hits)
    out["climbing_hits_sample"] = hits[:200]
    log(f"sweep done: {len(hits)} climbing hits, {out['seconds_sweep']} s")
    out["value_cycles"] = []
    out["replay"] = None
    certs = []
    if hits:
        t2 = time.monotonic()
        core, info = stage2(hits, Ty, Tx, log, deadline)
        out["stage2"] = info
        out["seconds_stage2"] = round(time.monotonic() - t2, 1)
        if core:
            cycles = shortest_cycles(core)
            out["value_cycles"] = cycles
            log(f"value cycles (shortest through each core node, up to 20): {cycles}")
            vals = set(core) if replay_vals is None else set(replay_vals) & set(core)
            if len(vals) > 300:
                vals = {v for cyc in cycles for v in cyc}
            rep = confirm_values(fams, vals, log, deadline)
            certs = rep.pop("certificates")
            out["replay"] = rep
        out["core"] = None if core is None else sorted(core)[:2000]
    out["certificates_found"] = len(certs)
    out["seconds_total"] = round(time.monotonic() - start, 1)
    return out, (S, Ty, Tx, G, hits), certs


def naive(fams):
    """Independent pure-Python value graph for small families (validation only)."""
    pairs = set()
    for f in fams:
        for x, tg, key in f.chunks():
            for c, y, ok in tg:
                for i in range(x.size):
                    d = f.describe(key, c, i)
                    pairs.add((value(d["src"]), value(d["tgt"])))
    G = min(y // x for x, y in pairs)
    by_y = {}
    for x, y in pairs:
        by_y.setdefault(y, set()).add(x)
    starts = {x for x, _ in pairs}
    adj, hits = {}, set()
    for x in starts:
        adj[x] = {}
        for j, z in enumerate(traj(x)):
            if z in by_y:
                for b in by_y[z]:
                    adj[x].setdefault(b, z)
                if j >= 1 and z >= G * x:
                    hits.add((x, z))
    return G, sorted(hits), cyclic_core(adj)


FAMILIES = {
    # dimension-3 shape, small: must contain the self-loops 31 -> 283 and 145 -> 577
    "validate": lambda: [
        Single("v1: |u|=1, sides<=2, n in 2..4, c in {2,4}", blocks(1), words(2), words(2),
               range(2, 5), [2, 4]),
        Double("v2: two single-letter blocks, sides<=1, n,m in 2..3, c,c' in {0,2}",
               blocks(1), blocks(1), words(1), words(1), words(1), range(2, 4), range(2, 4), [0, 2]),
    ],
    # dimension-4 shape, small: timing probe
    "probe": lambda: [
        Single("p1: |u|=1, sides<=3, n in 3..8, c in {6,12,18}", blocks(1), words(3), words(3),
               range(3, 9), [6, 12, 18]),
        Double("p2: two single-letter blocks, sides<=1, n,m in 3..4, c,c' in {0,6}",
               blocks(1), blocks(1), words(1), words(1), words(1), range(3, 5), range(3, 5), [0, 6]),
    ],
    "main": lambda: [
        Single("S1: |u|=1, sides<=4, n in 3..12, c in {6,12,18}", blocks(1), words(4), words(4),
               range(3, 13), [6, 12, 18]),
        Single("S2: |u|=2, sides<=3, n in 3..8, c in {6,12,18}", blocks(2), words(3), words(3),
               range(3, 9), [6, 12, 18]),
        Single("S3: |u|=3, sides<=2, n in 3..6, c in {6,12,18}", blocks(3), words(2), words(2),
               range(3, 7), [6, 12, 18]),
        Double("D1: two single-letter blocks, sides<=2, n,m in 3..6, c,c' in {0,6,12}",
               blocks(1), blocks(1), words(2), words(2), words(2), range(3, 7), range(3, 7),
               [0, 6, 12]),
    ],
}


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "validate"
    t0 = time.monotonic()

    def log(msg):
        print(f"[{time.monotonic() - t0:7.1f}] {msg}", flush=True)

    if mode == "validate":
        fams = FAMILIES["validate"]()
        out, (S, Ty, Tx, G, hits), certs = run(fams, 300.0, log, "validate", replay_vals=[31, 145])
        Gn, hits_n, core_n = naive(fams)
        core = set(out.get("core") or [])
        out["naive"] = {"G": Gn, "climbing_hits": len(hits_n), "core_size": len(core_n)}
        out["agree_G"] = Gn == G
        out["agree_hits"] = hits_n == hits
        out["agree_core"] = core_n == core
        out["contains_31_283"] = (31, 283) in hits and 31 in core
        out["contains_145_577"] = (145, 577) in hits and 145 in core
        out["replayed_certificates"] = [[(n["src"], n["tgt"]) for n in c["nodes"]] for c in certs]
        log(f"naive: G={Gn}, hits={len(hits_n)}, core={len(core_n)}; agree: "
            f"{out['agree_G']} {out['agree_hits']} {out['agree_core']}; "
            f"31->283 {out['contains_31_283']}; 145->577 {out['contains_145_577']}")
        out["replays_t11_t1111"] = [("<t11>", "<t1111>")] in out["replayed_certificates"]
        out["replays_tffff1_tffffff1"] = [("<tffff1>", "<tffffff1>")] in out["replayed_certificates"]
        log(f"replayed certificates: {len(certs)}; <t11> -> <t1111>: {out['replays_t11_t1111']}; "
            f"<tffff1> -> <tffffff1>: {out['replays_tffff1_tffffff1']}")
        name = "validate_summary.json"
    else:
        fam_name = sys.argv[2]
        budget = float(sys.argv[3]) if len(sys.argv) > 3 else 900.0
        fams = FAMILIES[fam_name]()
        out, _, certs = run(fams, budget, log, fam_name)
        name = f"search_{fam_name}.json"
        if certs:
            blob = json.dumps(certs[:3])
            if len(blob) > 900_000:           # keep one path per edge only
                for c in certs:
                    for e in c["edges"]:
                        e["per_rule"] = {r: p for r, p in e["per_rule"].items()
                                         if len(json.dumps(p)) < 20_000}
                blob = json.dumps(certs[:1])
            if len(blob) <= 900_000:
                with open(os.path.join(HERE, f"certificate_{fam_name}.json"), "w") as fh:
                    fh.write(blob)
            log(f"CERTIFICATES: {[[(n['src'], n['tgt']) for n in c['nodes']] for c in certs]}")
    out["climbing_hits_sample"] = out["climbing_hits_sample"][:100]
    blob = json.dumps(out, indent=1)
    assert len(blob) < 1_000_000, len(blob)
    with open(os.path.join(HERE, name), "w") as fh:
        fh.write(blob)
    log(f"wrote {name} ({len(blob)} bytes); total {out['seconds_total']} s")


if __name__ == "__main__":
    main()
