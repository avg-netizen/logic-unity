"""U4-cycles step 2 (second version): cycles of pumped pairs, searched at the level of values.

Reuses affine / words / blocks / confirm from lanes/claudep/U3-theoremN/pump4_search.py
and value from tracks/C-collatz/code/rewriting.py.  cycle4_search_v1.py is the first
version (string-level enumeration); this one enumerates distinct values instead, which is
what the test depends on, so the sides can be longer.

THE VALUE GRAPH.  A node is (p, u, n, c, q): source string <p u^n q> (value x), target
string <p u^(n+c) q> (value y > x).  Every auxiliary rule preserves the value of a string
and each dynamic rule applies the Collatz map T, so a derivation src(A) ->* tgt(B) forces
y_B onto the T-trajectory of x_A (x_A itself included: an edge may use auxiliary rules
only, or be empty).  Call that a value edge A -> B.  A cycle of pumped pairs is a cycle of
value edges.  Necessary condition, exact, no cap.

x and y depend on p only through the value v of <p>, and on q only through its affine map
(a, b):  x = a * U^n(v) + b,  y = a * U^(n+c)(v) + b,  U the affine map of the block u.
The search enumerates distinct v and distinct (a, b); it covers every string node whose
sides have the stated lengths.

STAGE 1 (climbing hits).  G = min over all nodes of floor(y / x).  Round a cycle
prod y_{i+1} / x_i = prod y_i / x_i >= G^k, so some edge has y_{i+1} >= G * x_i.  Stage 1
lists every (start value x, target value z) with z on the trajectory of x after >= 1 step
and z >= G * x.  If there is none, the family has no cycle of any length.

STAGE 2 (if stage 1 finds hits).  Every cycle passes through a climbing hit A -> B and then
stays in the forward closure of B under value edges.  Stage 2 builds that closure (value
edges found by trajectory + exact decoding of target values) and peels it; the remainder
is non-empty iff the family has a value cycle.

STAGE 3 (if a value cycle exists).  Decode to strings, replay every edge with confirm().

Exactness.  Vectorised trajectories run in int64 below 2^59; a trajectory that reaches
2^59 is redone in Python integers.  Targets >= 2^61 are not stored in the sorted table;
they are only reachable from the Python path, which decodes them exactly.  A table of
trajectory maxima below 2^25 prunes trajectories that can no longer reach G * x.

Modes:  validate              dimension-3 shape, compared with a naive string-level
                              computation; must rediscover <t11> -> <t1111>.
        run NAME [seconds]    budgeted dimension-4 search over FAMILIES[NAME].
"""
from __future__ import annotations

import json
import os
import random
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "U3-theoremN"))
from pump4_search import affine, words, blocks, confirm  # noqa: E402
from rewriting import value  # noqa: E402  (path added by pump4_search)

LIM = float(2 ** 61)
BIG = 2 ** 59
I64 = np.int64


def maps_by_word(ws):
    d = {}
    for w in ws:
        d.setdefault(affine(w), []).append(w)
    return d


class Sides:
    """Distinct affine maps (and distinct prefix values) of the words of length <= L."""

    def __init__(self, L):
        self.L = L
        self.words = words(L)
        self.by_map = maps_by_word(self.words)
        self.maps = sorted(self.by_map)
        self.a = np.array([m[0] for m in self.maps], dtype=I64)
        self.b = np.array([m[1] for m in self.maps], dtype=I64)
        self.af, self.bf = self.a.astype(float), self.b.astype(float)
        self.by_val = {}
        for (a, b), ws in self.by_map.items():
            self.by_val.setdefault(a + b, []).extend(ws)
        self.vals = np.array(sorted(self.by_val), dtype=I64)
        self.valset = set(self.by_val)

    def matching(self, y):
        """maps (a, b) and w with y = a*w + b, w >= 1."""
        if y < 2 ** 62:
            r = y - self.b
            sel = np.nonzero((r > 0) & (r % self.a == 0))[0]
            return [(self.maps[j], int(r[j]) // self.maps[j][0]) for j in sel]
        return [((a, b), (y - b) // a) for a, b in self.maps if y - b > 0 and (y - b) % a == 0]


def iterate(au, bu, n, x):
    for _ in range(n):
        x = au * x + bu
    return x


class Single:
    """Nodes <p u^n q> -> <p u^(n+c) q>;  |u| = bl primitive, |p| <= sp, |q| <= sq."""

    def __init__(self, name, bl, sp, sq, ns, cs):
        self.name, self.bl = name, bl
        self.P, self.Q = Sides(sp), Sides(sq)
        self.ublocks = maps_by_word(blocks(bl))
        self.U = sorted(self.ublocks)
        self.ns, self.cs = list(ns), list(cs)
        self.ms = sorted({n + c for n in self.ns for c in self.cs})
        self.cset, self.mset = set(self.cs), set(self.ms)
        self.G = None

    def counts(self):
        grid = len(self.P.vals) * len(self.Q.maps) * len(self.U)
        strings = len(self.P.words) * len(self.Q.words) * sum(len(v) for v in self.ublocks.values())
        return {"string_nodes": strings * len(self.ns) * len(self.cs),
                "value_nodes": grid * len(self.ns) * len(self.cs),
                "cap_starts": grid * len(self.ns), "cap_targets": grid * len(self.ms)}

    def _powers(self, au, bu):
        Yi, Yf = [self.P.vals], [self.P.vals.astype(float)]
        for _ in range(max(self.ms)):
            Yi.append(Yi[-1] * au + bu)        # int64; wraps when huge (masked by Yf)
            Yf.append(Yf[-1] * au + bu)
        return Yi, Yf

    def _grid(self, Yi, Yf, m):
        return ((Yi[m][:, None] * self.Q.a + self.Q.b).ravel(),
                (Yf[m][:, None] * self.Q.af + self.Q.bf).ravel())

    def scan(self):
        G = None
        cmin = min(self.cs)
        for au, bu in self.U:
            Yi, Yf = self._powers(au, bu)
            for n in self.ns:
                x, xf = self._grid(Yi, Yf, n)
                assert xf.max() < LIM
                y, yf = self._grid(Yi, Yf, n + cmin)
                ok = yf < LIM
                if ok.any():
                    g = int((y[ok] // x[ok]).min())
                    G = g if G is None else min(G, g)
                yield "start", x
            for m in self.ms:
                y, yf = self._grid(Yi, Yf, m)
                yield "target", (y if yf.max() < LIM else y[yf < LIM])
        self.G = G

    def preimages(self, y):
        """start values x of the nodes of this family whose target value is y (exact)."""
        out = set()
        mmax = max(self.ms)
        for (a, b), w0 in self.Q.matching(y):
            for au, bu in self.U:
                w = w0
                for m in range(1, mmax + 1):
                    r = w - bu
                    if r <= 0 or r % au:
                        break
                    w = r // au
                    if m in self.mset and w in self.P.valset:
                        for n in self.ns:
                            if m - n in self.cset:
                                out.add(a * iterate(au, bu, n, w) + b)
        return out

    def string_nodes(self, vals, cap):
        wx = np.array(sorted(vals), dtype=I64)
        nq = len(self.Q.maps)
        out = []
        for au, bu in self.U:
            Yi, Yf = self._powers(au, bu)
            for n in self.ns:
                x, _ = self._grid(Yi, Yf, n)
                for i in np.nonzero(np.isin(x, wx))[0]:
                    v, (a, b) = int(self.P.vals[i // nq]), self.Q.maps[i % nq]
                    for c in self.cs:
                        y = a * iterate(au, bu, n + c, v) + b
                        for u in self.ublocks[au, bu]:
                            for p in self.P.by_val[v]:
                                for q in self.Q.by_map[a, b]:
                                    d = {"family": self.name, "src": "<" + p + u * n + q + ">",
                                         "tgt": "<" + p + u * (n + c) + q + ">",
                                         "p": p, "u": u, "q": q, "n": n, "c": c}
                                    out.append((int(x[i]), y, d))
                                    if len(out) >= cap:
                                        return out
        return out

    def naive_pairs(self):
        for p in self.P.words:
            for u in blocks(self.bl):
                for q in self.Q.words:
                    for n in self.ns:
                        for c in self.cs:
                            yield (value("<" + p + u * n + q + ">"),
                                   value("<" + p + u * (n + c) + q + ">"))


class Double:
    """Nodes <p u^n q v^m r> -> <p u^(n+c) q v^(m+c') r>, u, v single letters,
    (c, c') != (0, 0), |p| <= sp, |q| <= sq, |r| <= sr.

    Such a value edge is two single pumps composed (pumpCycle_two_of_double in
    TheoremNCycle.lean), or one single pump with a long side when c or c' is 0.
    """

    def __init__(self, name, sp, sq, sr, ns, ms, cs):
        self.name = name
        self.P, self.Q, self.R = Sides(sp), Sides(sq), Sides(sr)
        self.ublocks = maps_by_word(blocks(1))
        self.U = sorted(self.ublocks)
        self.ns, self.ms, self.cs = list(ns), list(ms), list(cs)
        assert 0 in self.cs
        self.cset = set(self.cs)
        self.cc = [(c, c2) for c in self.cs for c2 in self.cs if (c, c2) != (0, 0)]
        self.need_a = sorted({n + c for n in self.ns for c in self.cs})
        self.need_b = sorted({m + c for m in self.ms for c in self.cs})
        self.start_pairs = {(n, m) for n in self.ns for m in self.ms}
        self.target_pairs = {(n + c, m + c2) for n in self.ns for m in self.ms for c, c2 in self.cc}
        self.G = None

    def counts(self):
        grid = len(self.P.vals) * len(self.Q.maps) * len(self.R.maps) * len(self.U) ** 2
        strings = len(self.P.words) * len(self.Q.words) * len(self.R.words) * 25
        k = len(self.ns) * len(self.ms) * len(self.cc)
        return {"string_nodes": strings * k, "value_nodes": grid * k,
                "cap_starts": grid * len(self.start_pairs),
                "cap_targets": grid * len(self.target_pairs)}

    def _powers(self, au, bu):
        Yi, Yf = [self.P.vals], [self.P.vals.astype(float)]
        for _ in range(max(self.need_a)):
            Yi.append(Yi[-1] * au + bu)
            Yf.append(Yf[-1] * au + bu)
        return Yi, Yf

    def _grids(self, au, bu, av, bv, wanted):
        """{(a, b): (int grid, float grid)} for the exponent pairs in wanted."""
        Yi, Yf = self._powers(au, bu)
        out = {}
        for a in sorted({a for a, _ in wanted}):
            W = Yi[a][:, None] * self.Q.a + self.Q.b
            Wf = Yf[a][:, None] * self.Q.af + self.Q.bf
            bs = {b for a2, b in wanted if a2 == a}
            for b in range(max(bs) + 1):
                if b in bs:
                    out[a, b] = ((W[:, :, None] * self.R.a + self.R.b).ravel(),
                                 (Wf[:, :, None] * self.R.af + self.R.bf).ravel())
                W = W * av + bv
                Wf = Wf * av + bv
        return out

    def scan(self):
        G = None
        cmin = min(c for c in self.cs if c > 0)
        for au, bu in self.U:
            for av, bv in self.U:
                grids = self._grids(au, bu, av, bv, self.start_pairs | self.target_pairs)
                for n, m in sorted(self.start_pairs):
                    x, xf = grids[n, m]
                    assert xf.max() < LIM
                    for key in ((n + cmin, m), (n, m + cmin)):
                        y, yf = grids[key]
                        ok = yf < LIM
                        if ok.any():
                            g = int((y[ok] // x[ok]).min())
                            G = g if G is None else min(G, g)
                    yield "start", x
                for key in sorted(self.target_pairs):
                    y, yf = grids[key]
                    yield "target", (y if yf.max() < LIM else y[yf < LIM])
        self.G = G

    def preimages(self, y):
        out = set()
        sa, sb = set(self.need_a), set(self.need_b)
        for (a2, b2), w0 in self.R.matching(y):
            for av, bv in self.U:
                w = w0
                for bexp in range(max(self.need_b) + 1):
                    if bexp in sb:
                        for (a1, b1), z0 in self.Q.matching(w):
                            for au, bu in self.U:
                                z = z0
                                for aexp in range(max(self.need_a) + 1):
                                    if aexp in sa and z in self.P.valset:
                                        for n in self.ns:
                                            c = aexp - n
                                            if c not in self.cset:
                                                continue
                                            for m in self.ms:
                                                c2 = bexp - m
                                                if c2 not in self.cset or (c == 0 and c2 == 0):
                                                    continue
                                                X = a1 * iterate(au, bu, n, z) + b1
                                                out.add(a2 * iterate(av, bv, m, X) + b2)
                                    r = z - bu
                                    if r <= 0 or r % au:
                                        break
                                    z = r // au
                    r = w - bv
                    if r <= 0 or r % av:
                        break
                    w = r // av
        return out

    def string_nodes(self, vals, cap):
        wx = np.array(sorted(vals), dtype=I64)
        nq, nr = len(self.Q.maps), len(self.R.maps)
        out = []
        for au, bu in self.U:
            for av, bv in self.U:
                grids = self._grids(au, bu, av, bv, self.start_pairs)
                for n, m in sorted(self.start_pairs):
                    x = grids[n, m][0]
                    for i in np.nonzero(np.isin(x, wx))[0]:
                        v = int(self.P.vals[i // (nq * nr)])
                        a1, b1 = self.Q.maps[(i // nr) % nq]
                        a2, b2 = self.R.maps[i % nr]
                        for c, c2 in self.cc:
                            X = a1 * iterate(au, bu, n + c, v) + b1
                            y = a2 * iterate(av, bv, m + c2, X) + b2
                            for u in self.ublocks[au, bu]:
                                for vv in self.ublocks[av, bv]:
                                    for p in self.P.by_val[v]:
                                        for q in self.Q.by_map[a1, b1]:
                                            for r in self.R.by_map[a2, b2]:
                                                d = {"family": self.name,
                                                     "src": "<" + p + u * n + q + vv * m + r + ">",
                                                     "tgt": "<" + p + u * (n + c) + q + vv * (m + c2) + r + ">",
                                                     "p": p, "u": u, "q": q, "v": vv, "r": r,
                                                     "n": n, "m": m, "c": c, "c2": c2}
                                                out.append((int(x[i]), y, d))
                                                if len(out) >= cap:
                                                    return out
        return out

    def naive_pairs(self):
        L = blocks(1)
        for p in self.P.words:
            for u in L:
                for q in self.Q.words:
                    for v in L:
                        for r in self.R.words:
                            for n in self.ns:
                                for m in self.ms:
                                    for c, c2 in self.cc:
                                        yield (value("<" + p + u * n + q + v * m + r + ">"),
                                               value("<" + p + u * (n + c) + q + v * (m + c2) + r + ">"))


def build_table(B):
    """M[z] = maximum of the T-trajectory of z (z included), for z < B."""
    drop = np.arange(B, dtype=I64) >> 1          # even z: next value below z is z/2
    lmax = np.arange(B, dtype=I64)
    drop[1], lmax[1] = 1, 2                      # 1 -> 2 -> 1
    idx = np.arange(3, B, 2, dtype=I64)
    cur, mx = idx.copy(), idx.copy()
    while cur.size:
        h = cur >> 1
        odd = cur & 1
        cur += 1
        cur *= odd
        cur += h
        np.maximum(mx, cur, out=mx)
        done = cur < idx
        if done.any():
            drop[idx[done]] = cur[done]
            lmax[idx[done]] = mx[done]
            keep = ~done
            cur, mx, idx = cur[keep], mx[keep], idx[keep]
    M, ptr = lmax, drop
    while True:
        M = np.maximum(M, M[ptr])
        if (ptr <= 1).all():
            break
        ptr = ptr[ptr]
    return M


def traj(x):
    vals = [x]
    while x != 1:
        x = x >> 1 if not x & 1 else (3 * x + 1) >> 1
        vals.append(x)
    return vals


def collect(fams, log):
    cap = sum(f.counts()["cap_targets"] for f in fams)
    Ty = np.empty(cap, I64)
    k = 0
    starts = []
    stats = []
    for f in fams:
        t0 = time.monotonic()
        k0 = k
        mine = []
        limit = 60_000_000
        for kind, arr in f.scan():
            if kind == "start":
                mine.append(np.unique(arr))
                if sum(a.size for a in mine) > limit:           # keep the working set small
                    mine = [np.unique(np.concatenate(mine))]
                    limit = max(limit, 2 * mine[0].size)        # amortised: no merge per chunk
            else:
                Ty[k:k + arr.size] = arr
                k += arr.size
        starts.append(np.unique(np.concatenate(mine)))
        del mine
        rec = {"family": f.name}
        rec.update(f.counts())
        rec.update({"targets_stored_below_2^61": k - k0, "G": f.G,
                    "seconds": round(time.monotonic() - t0, 1)})
        stats.append(rec)
        log(str(rec))
    S = np.unique(np.concatenate(starts))
    del starts
    Ty = Ty[:k]
    Ty.sort()
    return S, Ty, min(f.G for f in fams), stats


def in_table(Ty, zz):
    pos = np.searchsorted(Ty, zz)
    pos[pos == Ty.size] = Ty.size - 1
    return Ty[pos] == zz


def sweep(S, Ty, G, M, fams, log, deadline, chunk=1 << 18):
    """All (x, z): x in S, z on the trajectory of x after >= 1 step, z >= G*x, z a target."""
    B = M.size
    hits, slow = [], []
    steps = tested = pruned0 = 0
    zmax = 0
    assert G >= 2
    t0 = time.monotonic()
    done_starts = 0
    for i in range(0, S.size, chunk):
        if time.monotonic() > deadline:
            break
        x0 = S[i:i + chunk]
        done_starts = i + x0.size
        assert int(x0.max()) * G < BIG
        thr = x0 * G
        keep = ~((x0 < B) & (M[np.minimum(x0, B - 1)] < thr))
        pruned0 += int(x0.size - keep.sum())
        x0, thr = x0[keep], thr[keep]
        z = x0.copy()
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
                mi = np.nonzero(m)[0]
                zz, xs = z[mi], x0[mi]
                big = zz >= BIG
                if big.any():            # leave the int64 path: redo exactly in Python
                    slow += xs[big].tolist()
                    z[mi[big]] = 1
                    zz, xs = zz[~big], xs[~big]
                if zz.size:
                    zmax = max(zmax, int(zz.max()))
                    tested += zz.size
                    hit = in_table(Ty, zz)
                    if hit.any():
                        hits += list(zip(xs[hit].tolist(), zz[hit].tolist()))
            it += 1
            if it % 4 == 0:
                keep = z > 2             # 1 -> 2 -> 1; neither is a target value
                sm = z < B
                if sm.any():
                    keep &= ~(sm & (M[np.minimum(z, B - 1)] < thr))
                if not keep.all():
                    z, x0, thr = z[keep], x0[keep], thr[keep]
        if (i // chunk) % 100 == 0:
            log(f"  sweep {done_starts}/{S.size} starts, {len(hits)} hits, "
                f"{len(slow)} slow, {time.monotonic() - t0:.0f} s")
    slow_hits = 0
    for x in sorted(set(slow)):
        for z in traj(x)[1:]:
            if z >= G * x:
                tested += 1
                if z < 2 ** 61:
                    h = bool(in_table(Ty, np.array([z], dtype=I64))[0])
                else:
                    h = any(f.preimages(z) for f in fams)
                if h:
                    hits.append((x, z))
                    slow_hits += 1
    return sorted(set(hits)), {
        "starts_swept": done_starts, "sweep_complete": done_starts == S.size,
        "starts_pruned_by_table_at_once": pruned0, "trajectory_steps": steps,
        "climbing_values_tested": tested, "max_climbing_value_int64_path": zmax,
        "starts_redone_in_python": len(set(slow)), "hits_from_python_path": slow_hits}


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


def stage2(hits, fams, Ty, log, deadline):
    cache = {}

    def pre(y):
        if y not in cache:
            s = set()
            for f in fams:
                s |= f.preimages(y)
            cache[y] = s
        return cache[y]

    def succ(x):
        """value edges out of start value x: {start value x' : target value used}."""
        tv = traj(x)
        small = np.array([v for v in tv if v < 2 ** 61], dtype=I64)
        cand = small[in_table(Ty, small)].tolist() + [v for v in tv if v >= 2 ** 61]
        out = {}
        for z in cand:
            p = pre(z)
            assert p or z >= 2 ** 61, ("target table and decoder disagree", z)
            for xx in p:
                out.setdefault(xx, z)
        return out

    seeds = set()
    for _xa, y in hits:
        p = pre(y)
        assert p, ("target table and decoder disagree", y)
        seeds |= p
    adj = {}
    frontier = list(seeds)
    while frontier:
        nxt = []
        for x in frontier:
            if x in adj:
                continue
            if time.monotonic() > deadline:
                return None, {"closure_complete": False, "closure_size": len(adj)}
            adj[x] = succ(x)
            nxt += [b for b in adj[x] if b not in adj]
        frontier = nxt
    core = cyclic_core(adj)
    info = {"closure_complete": True, "seeds": len(seeds), "closure_size": len(adj),
            "value_edges_in_closure": sum(len(v) for v in adj.values()),
            "target_values_decoded": len(cache), "core_size": len(core)}
    log(str(info))
    return {a: {b: y for b, y in adj[a].items() if b in core} for a in core}, info


def shortest_cycles(core, limit=20):
    """One shortest cycle through each core node (BFS), deduplicated by node set."""
    seen, out = set(), []
    for a in sorted(core):
        par = {}
        frontier = [a]
        cyc = None
        while frontier and cyc is None:
            nxt = []
            for w in frontier:
                for b in core[w]:
                    if b == a:
                        cyc = [w]
                        while cyc[-1] != a:
                            cyc.append(par[cyc[-1]])
                        cyc.reverse()
                        break
                    if b not in par:
                        par[b] = w
                        nxt.append(b)
                if cyc is not None:
                    break
            frontier = nxt
        if cyc is not None and frozenset(cyc) not in seen:
            seen.add(frozenset(cyc))
            out.append(cyc)
            if len(out) >= limit:
                break
    return out


def confirm_values(fams, vals, log, deadline, cap=3_000_000, per_edge=60.0, node_cap=4000):
    """String-level replay on the nodes whose start value is in vals.

    Node graph: N -> N' iff confirm() finds a derivation src(N) ->* tgt(N').  A cycle of
    pumped pairs inside vals is a cycle of this graph whose edges together use all rules.
    """
    nodes = []
    for f in fams:
        nodes += f.string_nodes(vals, node_cap - len(nodes))
        if len(nodes) >= node_cap:
            break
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
                    cache[key] = confirm(key[0], key[1],
                                         min(deadline, time.monotonic() + per_edge), cap)
            if cache[key]["status"] == "found":
                adj[i][j] = key
    core = cyclic_core(adj)
    sub = {a: {b: adj[a][b] for b in adj[a] if b in core} for a in core}
    count = {st: sum(1 for r in cache.values() if r["status"] == st)
             for st in ("found", "absent", "undecided")}
    out = {"start_values": sorted(vals)[:200], "string_nodes": len(nodes),
           "string_nodes_capped": len(nodes) >= node_cap, "string_pairs_tested": len(cache),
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
    log(f"  replay: {len(nodes)} string nodes, string pairs {count}, node core {len(core)}, "
        f"cycles {len(out['cycles'])}, with all rules {len(out['certificates'])}")
    return out


def run(fams, budget, log, table_bits=25, replay_vals=None):
    start = time.monotonic()
    deadline = start + budget
    out = {"budget_seconds": budget}
    M = build_table(1 << table_bits)
    out["seconds_table"] = round(time.monotonic() - start, 1)
    log(f"trajectory-maximum table below 2^{table_bits}: {out['seconds_table']} s")
    t0 = time.monotonic()
    S, Ty, G, stats = collect(fams, log)
    out["families"] = stats
    out["string_nodes"] = sum(s["string_nodes"] for s in stats)
    out["value_nodes"] = sum(s["value_nodes"] for s in stats)
    out["targets_stored"] = int(Ty.size)
    out["distinct_start_values"] = int(S.size)
    out["largest_start_value"] = int(S.max())
    out["G"] = G
    out["seconds_collect"] = round(time.monotonic() - t0, 1)
    log(f"collected: {out['string_nodes']} string nodes, {out['value_nodes']} value nodes, "
        f"{Ty.size} targets stored, {S.size} distinct starts, G={G}, {out['seconds_collect']} s")
    t1 = time.monotonic()
    hits, sw = sweep(S, Ty, G, M, fams, log, deadline)
    out.update(sw)
    out["seconds_sweep"] = round(time.monotonic() - t1, 1)
    out["climbing_hits"] = len(hits)
    out["climbing_hits_sample"] = hits[:100]
    out["largest_climbing_hit"] = max(hits, key=lambda h: h[1]) if hits else None
    log(f"sweep done ({'complete' if sw['sweep_complete'] else 'INCOMPLETE'}): "
        f"{len(hits)} climbing hits, {out['seconds_sweep']} s")
    out["value_cycles"] = []
    out["replay"] = None
    certs = []
    core = {}
    if hits:
        t2 = time.monotonic()
        core, info = stage2(hits, fams, Ty, log, deadline)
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
    return out, (S, Ty, G, hits, M, core), certs


def naive(fams, G):
    """Independent string-level value graph for small families (validation only)."""
    pairs = set()
    for f in fams:
        pairs.update(f.naive_pairs())
    Gn = min(y // x for x, y in pairs)
    by_y = {}
    for x, y in pairs:
        by_y.setdefault(y, set()).add(x)
    adj, hits = {}, set()
    for x in {x for x, _ in pairs}:
        adj[x] = {}
        for j, z in enumerate(traj(x)):
            if z in by_y:
                for b in by_y[z]:
                    adj[x].setdefault(b, z)
                if j >= 1 and z >= G * x:
                    hits.add((x, z))
    return Gn, len(pairs), sorted(hits), cyclic_core(adj)


C3 = [6, 12, 18]
FAMILIES = {
    # dimension-3 shape, small: must contain the self-loops 31 -> 283 and 145 -> 577
    "validate": lambda: [
        Single("v1: |u|=1, sides<=2, n in 2..4, c in {2,4}", 1, 2, 2, range(2, 5), [2, 4]),
        Single("v3: |u|=2, sides<=1, n in 2..3, c in {2}", 2, 1, 1, range(2, 4), [2]),
        Double("v2: two single-letter blocks, sides<=1, n,m in 2..3, c,c' in {0,2}",
               1, 1, 1, range(2, 4), range(2, 4), [0, 2]),
    ],
    # dimension-4 shape, timing probe
    "probe": lambda: [
        Single("p1: |u|=1, sides<=5, n in 3..12, c in {6,12,18}", 1, 5, 5, range(3, 13), C3),
        Single("p2: |u|=2, sides<=3, n in 3..8, c in {6,12,18}", 2, 3, 3, range(3, 9), C3),
        Double("p3: two single-letter blocks, sides<=2, n,m in 3..6, c,c' in {0,6,12}",
               2, 2, 2, range(3, 7), range(3, 7), [0, 6, 12]),
    ],
    # "main" was killed at its 700 s limit while sorting (the collector merged the start
    # values once per chunk; fixed since).  "main2" is the rerun on the remaining budget:
    # the same families with a smaller exponent range for S1.
    "main2": lambda: [
        Single("S1': |u|=1, sides<=6, n in 3..8, c in {6,12}", 1, 6, 6, range(3, 9), [6, 12]),
        Single("S2: |u|=2, sides<=5, n in 3..8, c in {6,12,18}", 2, 5, 5, range(3, 9), C3),
        Single("S3: |u|=3, sides<=4, n in 3..6, c in {6,12}", 3, 4, 4, range(3, 7), [6, 12]),
        Single("S4: |u|=4, sides<=3, n in 3..5, c in {6,12}", 4, 3, 3, range(3, 6), [6, 12]),
        Double("D1: two single-letter blocks, sides<=2, n,m in 3..8, c,c' in {0,6,12}",
               2, 2, 2, range(3, 9), range(3, 9), [0, 6, 12]),
        Double("D2: two single-letter blocks, sides<=3,<=2,<=3, n,m in 3..5, c,c' in {0,6}",
               3, 2, 3, range(3, 6), range(3, 6), [0, 6]),
    ],
    "main": lambda: [
        Single("S1: |u|=1, sides<=6, n in 3..12, c in {6,12,18}", 1, 6, 6, range(3, 13), C3),
        Single("S2: |u|=2, sides<=5, n in 3..8, c in {6,12,18}", 2, 5, 5, range(3, 9), C3),
        Single("S3: |u|=3, sides<=4, n in 3..6, c in {6,12}", 3, 4, 4, range(3, 7), [6, 12]),
        Single("S4: |u|=4, sides<=3, n in 3..5, c in {6,12}", 4, 3, 3, range(3, 6), [6, 12]),
        Double("D1: two single-letter blocks, sides<=2, n,m in 3..8, c,c' in {0,6,12}",
               2, 2, 2, range(3, 9), range(3, 9), [0, 6, 12]),
        Double("D2: two single-letter blocks, sides<=3,<=2,<=3, n,m in 3..5, c,c' in {0,6}",
               3, 2, 3, range(3, 6), range(3, 6), [0, 6]),
    ],
}


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "validate"
    t0 = time.monotonic()

    def log(msg):
        print(f"[{time.monotonic() - t0:7.1f}] {msg}", flush=True)

    if mode == "validate":
        fams = FAMILIES["validate"]()
        out, (S, Ty, G, hits, M, core), certs = run(fams, 300.0, log, table_bits=10,
                                                    replay_vals=[31, 145])
        Gn, npairs, hits_n, core_n = naive(fams, G)
        rnd = random.Random(1)
        # z = 1 is excluded: the table stores 2 there (1 -> 2 -> 1), traj(1) stops at 1
        zs = [rnd.randrange(2, M.size) for _ in range(3000)] + [2, 3, 27, M.size - 1]
        out["table_agrees_on_sample"] = all(int(M[z]) == max(traj(z)) for z in zs)
        out["naive"] = {"G": Gn, "distinct_value_pairs": npairs, "climbing_hits": len(hits_n),
                        "core_size": len(core_n)}
        out["agree_G"] = Gn == G
        out["agree_hits"] = hits_n == hits
        out["agree_core"] = core_n == set(core)
        # decoder against enumeration: every naive pair must decode
        bad = 0
        pairs = set()
        for f in fams:
            pairs.update(f.naive_pairs())
        by_y = {}
        for x, y in pairs:
            by_y.setdefault(y, set()).add(x)
        for y, xs in by_y.items():
            dec = set()
            for f in fams:
                dec |= f.preimages(y)
            bad += dec != xs
        out["decoder_agrees_on_all_targets"] = bad == 0
        out["contains_31_283"] = (31, 283) in hits and 31 in core
        out["contains_145_577"] = (145, 577) in hits and 145 in core
        rc = [[(n["src"], n["tgt"]) for n in c["nodes"]] for c in certs]
        out["replayed_certificates"] = len(rc)
        out["replays_t11_t1111"] = [("<t11>", "<t1111>")] in rc
        out["replays_tffff1_tffffff1"] = [("<tffff1>", "<tffffff1>")] in rc
        log(f"naive: G={Gn}, pairs={npairs}, hits={len(hits_n)}, core={len(core_n)}; agree G/hits/core: "
            f"{out['agree_G']} {out['agree_hits']} {out['agree_core']}; decoder {bad == 0}; "
            f"table {out['table_agrees_on_sample']}")
        log(f"31->283 {out['contains_31_283']}; 145->577 {out['contains_145_577']}; replayed "
            f"{len(rc)}; <t11> -> <t1111>: {out['replays_t11_t1111']}; "
            f"<tffff1> -> <tffffff1>: {out['replays_tffff1_tffffff1']}")
        name = "v2_validate_summary.json"
    else:
        fam_name = sys.argv[2]
        budget = float(sys.argv[3]) if len(sys.argv) > 3 else 900.0
        fams = FAMILIES[fam_name]()
        out, _, certs = run(fams, budget, log)
        name = f"v2_search_{fam_name}.json"
        if certs:
            blob = json.dumps(certs[:3])
            if len(blob) > 900_000:           # keep one path per edge only
                for c in certs:
                    for e in c["edges"]:
                        e["per_rule"] = {r: p for r, p in e["per_rule"].items()
                                         if len(json.dumps(p)) < 20_000}
                blob = json.dumps(certs[:1])
            if len(blob) <= 900_000:
                with open(os.path.join(HERE, f"v2_certificate_{fam_name}.json"), "w") as fh:
                    fh.write(blob)
            log(f"CERTIFICATES: {[[(n['src'], n['tgt']) for n in c['nodes']] for c in certs]}")
    blob = json.dumps(out, indent=1)
    assert len(blob) < 1_000_000, len(blob)
    with open(os.path.join(HERE, name), "w") as fh:
        fh.write(blob)
    log(f"wrote {name} ({len(blob)} bytes); total {out['seconds_total']} s")


if __name__ == "__main__":
    main()
