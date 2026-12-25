"""Independent test of Kruskal-type embeddings on HN pointer forests (A-R999).

Tests whether any of four Kruskal-type embeddings on hereditarily normalized (HN)
pointer lists is simultaneously (1) non-trivial (strictly wider than prefix),
(2) rank-monotone on exact-ranked HN patterns, and (3) a WQO.
"""
import itertools
import sys

CODE_DIR = "/srv/vault/projects/logic-unity/tracks/A-reflection-algebra/code"
sys.path.insert(0, CODE_DIR)

import blp as B
import i1_normalized_coverings as nc
import r1


def ancestors(ptrs, i):
    """Set of ancestors of 1-based node i (excluding 0)."""
    res = set()
    cur = ptrs[i - 1]
    while cur > 0:
        res.add(cur)
        cur = ptrs[cur - 1]
    return res


def lca(ptrs, i, j):
    """Lowest common ancestor of 1-based nodes i, j (0 if in different trees)."""
    ai = [i]
    cur = ptrs[i - 1]
    while cur > 0:
        ai.append(cur)
        cur = ptrs[cur - 1]
    s = set(ai)
    cur = j
    while cur > 0:
        if cur in s:
            return cur
        cur = ptrs[cur - 1]
    return 0


def build_children(ptrs):
    ch = {i: [] for i in range(len(ptrs) + 1)}
    for i, u in enumerate(ptrs, 1):
        ch[u].append(i)
    return ch


def kruskal_ordered_forest(p1, p2):
    """Standard ordered-forest Kruskal embedding of T(p1) into T(p2)."""
    c1, c2 = build_children(p1), build_children(p2)
    memo = {}

    def emb_tree(u, v):
        key = ("t", u, v)
        if key in memo:
            return memo[key]
        # Option 1: u embeds into some child of v
        if any(emb_tree(u, w) for w in c2[v]):
            memo[key] = True
            return True
        # Option 2: u maps to v, and children of u embed into children of v in order
        res = emb_seq(c1[u], c2[v])
        memo[key] = res
        return res

    def emb_seq(s1, s2):
        key = ("s", tuple(s1), tuple(s2))
        if key in memo:
            return memo[key]
        if not s1:
            memo[key] = True
            return True
        if not s2:
            memo[key] = False
            return False
        res = emb_seq(s1, s2[1:]) or (emb_tree(s1[0], s2[0]) and emb_seq(s1[1:], s2[1:]))
        memo[key] = res
        return res

    return emb_seq(c1[0], c2[0])


def linear_tree_embeddings(p1, p2, mode):
    """Find a strictly increasing f: [1..k] -> [1..m] satisfying tree condition.
    mode == 'kruskal': f preserves strict ancestry and lca(f(i),f(j)) = f(lca(i,j))
                       (with f(0) = 0).
    mode == 'poset':   f preserves strict ancestry and non-ancestry (poset emb).
    mode == 'parent':  f preserves exact parent (p2[f(i)-1] == f(p1[i-1]), f(0)=0).
    """
    k, m = len(p1), len(p2)
    if k > m:
        return None
    anc1 = [None] + [ancestors(p1, i) for i in range(1, k + 1)]
    anc2 = [None] + [ancestors(p2, j) for j in range(1, m + 1)]
    lca1 = {(i, j): lca(p1, i, j) for i in range(1, k + 1) for j in range(i + 1, k + 1)}
    lca2 = {(i, j): lca(p2, i, j) for i in range(1, m + 1) for j in range(i + 1, m + 1)}

    for comb in itertools.combinations(range(1, m + 1), k):
        f = [0] + list(comb)
        ok = True
        if mode == "parent":
            for i in range(1, k + 1):
                if p2[f[i] - 1] != f[p1[i - 1]]:
                    ok = False
                    break
        elif mode == "poset":
            for i in range(1, k + 1):
                for j in range(i + 1, k + 1):
                    in1 = i in anc1[j]
                    in2 = f[i] in anc2[f[j]]
                    if in1 != in2:
                        ok = False
                        break
                if not ok:
                    break
        elif mode == "kruskal":
            for i in range(1, k + 1):
                for j in range(i + 1, k + 1):
                    if lca2[(f[i], f[j])] != f[lca1[(i, j)]]:
                        ok = False
                        break
                if not ok:
                    break
        if ok:
            return comb
    return None


def fmt_cnf(a):
    if not a:
        return "0"
    parts = []
    for e, c in a:
        if not e:
            parts.append(str(c))
        else:
            es = fmt_cnf(e)
            base = "w" if es == "1" else f"w^({es})"
            parts.append(base if c == 1 else f"{base}*{c}")
    return " + ".join(parts)


def main():
    max_k = 5
    memo = {}
    exact = {}
    inferred = {}
    for k in range(0, max_k + 1):
        for ptrs in nc.hn_lists(k):
            p = nc.hn_pat(ptrs)
            try:
                r, is_exact = nc.rank(p, memo, [200])
                if is_exact:
                    exact[ptrs] = r
                else:
                    inferred[ptrs] = r
            except nc.Unknown:
                pass
    print(f"HN census k <= {max_k}: {len(exact)} exact, {len(inferred)} inferred", flush=True)

    items5 = sorted(exact.keys(), key=lambda t: (len(t), t))

    for name, fn in [
        ("R1: Ordered-forest Kruskal", lambda a, b: kruskal_ordered_forest(a, b)),
        ("R2: Linear-order-preserving Kruskal (exact LCA)", lambda a, b: linear_tree_embeddings(a, b, "kruskal")),
        ("R3: Linear-order-preserving poset embedding", lambda a, b: linear_tree_embeddings(a, b, "poset")),
        ("R4: Linear-order-preserving strict-parent embedding", lambda a, b: linear_tree_embeddings(a, b, "parent")),
    ]:
        total_pairs = 0
        non_prefix = 0
        violations = []
        for p1 in items5:
            for p2 in items5:
                if len(p1) > len(p2):
                    continue
                res = fn(p1, p2)
                if res:
                    total_pairs += 1
                    is_pref = (p2[: len(p1)] == p1)
                    if not is_pref:
                        non_prefix += 1
                    if exact[p1] > exact[p2]:
                        violations.append((p1, p2, res, exact[p1], exact[p2]))
        print(f"\n=== {name} (exact HN, k <= 5) ===")
        print(f"  pairs={total_pairs}, non_prefix={non_prefix}, violations={len(violations)}")
        for p1, p2, res, r1v, r2v in violations[:5]:
            print(f"  VIOLATION: P={p1} (rank {fmt_cnf(r1v)}) <= Q={p2} (rank {fmt_cnf(r2v)}) via {res}")


def make_An(n):
    """Explicit HN antichain A_n for R2/R3/R4 (2n+6 nodes): two 3-node chains
    linked by n interlocking 2-node arches."""
    ptrs = [0, 1, 0, 2]  # a1=1, a2=2(->1), r1=3(->0), a3=4(->2)
    for k in range(2, n + 1):
        ptrs.append(0)           # r_k at 2k+1
        ptrs.append(2 * k - 1)   # c_{k-1} at 2k+2 (-> r_{k-1})
    b1 = 2 * n + 3
    ptrs.extend([0, 2 * n + 1, b1, b1 + 2])  # b1, c_n(->r_n), b2(->b1), b3(->b2)
    return tuple(ptrs)


def check_antichain_and_inferred():
    As = [make_An(n) for n in range(2, 6)]
    print("\n=== Explicit HN Antichain {A_n} under R3 (hence R2, R4) ===", flush=True)
    for idx, a in enumerate(As, 2):
        assert nc.is_hn(nc.hn_pat(a))
        print(f"  A_{idx} (k={len(a)}): {a}")
    ok = True
    for i in range(len(As)):
        for j in range(i + 1, len(As)):
            if linear_tree_embeddings(As[i], As[j], "poset") is not None:
                ok = False
    print(f"  R3 antichain verified for n=2..5: {ok}", flush=True)

    # Also check R2/R3/R4 on all 144 exact+inferred HN patterns (k <= 5)
    memo = {}
    all5 = {}
    for k in range(0, 6):
        for ptrs in nc.hn_lists(k):
            try:
                r, ex = nc.rank(nc.hn_pat(ptrs), memo, [200])
                all5[ptrs] = (r, ex)
            except nc.Unknown:
                pass
    items = sorted(all5.keys(), key=lambda t: (len(t), t))
    print(f"\n=== R2/R3/R4 on ALL {len(all5)} ranked (exact+inferred) HN patterns (k <= 5) ===", flush=True)
    for mode in ("kruskal", "poset", "parent"):
        viols = []
        for p1 in items:
            for p2 in items:
                if len(p1) <= len(p2) and all5[p1][0] > all5[p2][0]:
                    res = linear_tree_embeddings(p1, p2, mode)
                    if res:
                        viols.append((p1, p2, res, all5[p1], all5[p2]))
        print(f"  mode={mode}: violations={len(viols)}", flush=True)
        for p1, p2, res, (r1v, e1), (r2v, e2) in viols[:5]:
            print(f"    VIOLATION: P={p1} ({fmt_cnf(r1v)}, exact={e1}) <= Q={p2} ({fmt_cnf(r2v)}, exact={e2}) via {res}")


if __name__ == "__main__":
    main()
    check_antichain_and_inferred()
