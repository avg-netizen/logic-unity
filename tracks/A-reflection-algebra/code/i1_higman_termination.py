"""Higman / Kruskal termination test for Qi's raw calls (I-1 rank existence, idea 5a).

Draft note: notes/drafts/I1-HIGMAN-TERMINATION-draft.md.

Principle.  If (WQO) is a well-quasi-order on valid patterns and no raw call chain
P ->+ Q (deletion, successor deletion, M, positive E(m)) has P (WQO) Q, then every call
tree is well-founded.  This script searches bounded call trees for chains P ->+ Q with
P embedded in Q, for several candidate embeddings, and reports the first pair found.

Candidates (all are WQOs on the region they are applied to; see the note for which are
WQOs outright and which only on bounded row shapes):

  H.ls     Higman subword embedding of the row word (rows 3..n), a row labelled by
           (length, step) under the product order.
  H.word   Higman, a row labelled by (word of entry classes, step); an entry x of row i
           is its own value if x < 3, else D(i - x); words compared by Higman with
           D(d) <= D(d') iff d <= d'.
  H.eq     Higman, labels = exact (length, step, base-entry mask) under equality
           (a WQO only on a region with boundedly many shapes).
  K.<ptr>.<lab>  planar homeomorphic (inf-preserving) Kruskal embedding of the pointer
           forest: row r hangs under row s[-3] (ptr=up) or under row s[l-1] (ptr=cut),
           at the root when that name is < 3; labels ls / eq as above.
  G.<ptr>.<lab>  Kruskal with Friedman's gap condition: labels compared by EQUALITY from
           a finite set (lab = step, or len), and every node strictly between the images
           of a parent and of its child has label >= the child's label.  G*.. adds the
           root gap (path from the virtual root).
  K.<ptr>.mark   (refinement d) K with the last row marked: it must map to the last row.
           Further pointers: crit = s[0], hi = s[l], up2 = s[-4] (a pointer >= own index
           or < 3 goes to the root).  .ms labels: base mask by equality, (length, step)
           by the product order (a WQO outright).
  X.<lab>  K.up.<lab> AND K.cut.<lab> (independent maps; an intersection of WQOs is a WQO).
  X5.mark  K.<ptr>.mark for all five pointers.
  T.copy.<lab>  the copy-interval term tree: row r references rows a..b that Copied would
           copy were r last; Higman word of these trees, last to last, Kruskal on trees.
  XT.mark  T.copy.eq AND X5.mark.

Spine version (compare only last-row-plus-context; on the first-bad spine frames embed by
prefix): moves are CUT moves P -> R, R a valid prefix of an actual child with
len R >= len P, starting from Stable patterns.  Objects compared:
  S.last   the last row's label (length, step), product order;
  S.chain  Higman on the pointer-ancestor chain of the last row (ptr=up), labels ls;
  S.tree   the root tree of the pointer forest containing the last row, last row marked,
           Kruskal (labels ls);
  S.word   the last row's (entry word, step) label;
  S.chain.eq, S.tree.eq, S.X.eq, S.X.mark, S.X5.mark, S.XT.mark  as named.

M-collapsed version (mode mnf): every child is M-normalized (M is rank-preserving) and only
M-normal patterns are compared.

    python3 i1_higman_termination.py raw   [DEPTH] [MAXLEN] [K] [BUDGET] [CANDS,...]
    python3 i1_higman_termination.py spine [DEPTH] [MAXLEN] [K] [BUDGET] [CANDS,...]
    python3 i1_higman_termination.py mnf   [DEPTH] [MAXLEN] [K] [BUDGET] [CANDS,...]
    python3 i1_higman_termination.py one   [K]        # single-call statistics
K = 0 runs only the long tapes.  BUDGET = nodes per start.

Bounded and exact; evidence only.
"""
from __future__ import annotations

import collections
import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import blp as B  # noqa: E402
from i1_small_census import patterns  # noqa: E402

sys.setrecursionlimit(100000)


# ------------------------------------------------------------------ calls
def calls(p, ms=(1, 2)):
    c = B.case(p)
    if c == "zero":
        return []
    if c == "del":
        return [("del", B.delete(p))]
    if c == "successor":
        return [("succ", B.delete(p))]
    if c == "M":
        return [("M", B.M(p))]
    return [("E%d" % m, B.E(p, m)) for m in ms]


def triv(p, i):
    rows, steps = p
    s, l = rows[i - 1], steps[i - 1]
    xs = [s[l]]
    while xs[-1] > s[l - 1]:
        xs.append(rows[xs[-1] - 1][-3])
    return len(xs) <= 2


def stable(p):
    return all(triv(p, i) for i in range(1, B.length(p) + 1) if B.suitable(p, i))


# ------------------------------------------------------------------ labels
def lab_ls(s, l, i):
    return (len(s), l)


def le_ls(a, b):
    return a[0] <= b[0] and a[1] <= b[1]


def lab_eq(s, l, i):
    return (len(s), l, tuple(x for x in s if x < 3))


def le_eq(a, b):
    return a == b


def entry_word(s, i):
    return tuple(x if x < 3 else 3 + (i - x) for x in s[:-2])


def le_cls(x, y):
    # 0,1,2 are base names (equality); >=3 encodes D(d), ordered by d
    if x < 3 or y < 3:
        return x == y
    return x <= y


def higman(a, b, le):
    j = 0
    for x in a:
        while j < len(b) and not le(x, b[j]):
            j += 1
        if j == len(b):
            return False
        j += 1
    return True


def lab_word(s, l, i):
    return (entry_word(s, i), l)


def le_word(a, b):
    return a[1] <= b[1] and higman(a[0], b[0], le_cls)


def le_ms(a, b):
    # base-entry mask by equality (finitely many), (length, step) by product order
    return a[2] == b[2] and a[0] <= b[0] and a[1] <= b[1]


LABELS = {"ls": (lab_ls, le_ls), "eq": (lab_eq, le_eq), "word": (lab_word, le_word),
          "ms": (lab_eq, le_ms)}


def row_labels(p, lab):
    return tuple(lab(s, l, i) for i, (s, l) in enumerate(zip(*p), 1) if i >= 3)


# ------------------------------------------------------------------ forests
def parents(p, ptr):
    """parent row index (0 = virtual root) of rows 3..n"""
    out = {}
    for i, (s, l) in enumerate(zip(*p), 1):
        if i < 3:
            continue
        x = {"up": lambda: s[-3], "cut": lambda: s[l - 1], "crit": lambda: s[0],
             "hi": lambda: s[l], "up2": lambda: s[-4] if len(s) >= 4 else 0}[ptr]()
        out[i] = x if 3 <= x < i else 0
    return out


def forest(p, ptr, lab, mark=False):
    par = parents(p, ptr)
    kids = collections.defaultdict(list)
    for i in sorted(par):
        kids[par[i]].append(i)
    n = B.length(p)
    labs = {0: None}
    for i, (s, l) in enumerate(zip(*p), 1):
        if i >= 3:
            labs[i] = lab(s, l, i)
            if mark:
                labs[i] = (i == n, labs[i])
    return {k: tuple(v) for k, v in kids.items()}, labs


def kruskal(F1, F2, le, gap=False, rootgap=False):
    """planar homeomorphic inf-preserving embedding of ordered forest F1 into F2
    (virtual roots 0 matched).  gap: Friedman's gap condition with labels compared by le
    (equality for gap), intermediate nodes need label >= child label (natural order)."""
    k1, l1 = F1
    k2, l2 = F2
    sys_memo_A, sys_memo_B = {}, {}

    def lab_ge(w, c):
        return l2[w] >= l1[c]

    def A(u, v):
        key = (u, v)
        if key in sys_memo_A:
            return sys_memo_A[key]
        if u != 0 and not le(l1[u], l2[v]):
            r = False
        else:
            cu, cv = k1.get(u, ()), k2.get(v, ())
            if len(cu) == 0:
                r = True
            else:
                gate = gap and (v != 0 or rootgap)
                r = higman(cu, cv, lambda c, w: Bf(c, w, gate))
        sys_memo_A[key] = r
        return r

    def Bf(c, w, gate):
        key = (c, w, gate)
        if key in sys_memo_B:
            return sys_memo_B[key]
        r = A(c, w)
        if not r and (not gate or lab_ge(w, c)):
            r = any(Bf(c, w2, gate) for w2 in k2.get(w, ()))
        sys_memo_B[key] = r
        return r

    return A(0, 0)


# ------------------------------------------------------------------ candidates
def C_higman(labname):
    lab, le = LABELS[labname]

    def f(P, Q):
        return higman(row_labels(P, lab), row_labels(Q, lab), le)
    return f


def C_kruskal(ptr, labname, mark=False):
    lab, le = LABELS[labname]
    le2 = (lambda a, b: a[0] == b[0] and le(a[1], b[1])) if mark else le

    def f(P, Q):
        return kruskal(forest(P, ptr, lab, mark), forest(Q, ptr, lab, mark), le2)
    return f


def gaplab(kind):
    if kind == "step":
        return lambda s, l, i: l
    return lambda s, l, i: len(s)


def C_gap(ptr, kind, rootgap):
    lab = gaplab(kind)

    def f(P, Q):
        return kruskal(forest(P, ptr, lab), forest(Q, ptr, lab),
                       lambda a, b: a == b, gap=True, rootgap=rootgap)
    return f


CANDS = collections.OrderedDict()
for ln in ("ls", "word", "ms", "eq"):
    CANDS["H." + ln] = C_higman(ln)
for ptr in ("up", "cut"):
    for ln in ("ls", "ms", "eq"):
        CANDS["K.%s.%s" % (ptr, ln)] = C_kruskal(ptr, ln)
    CANDS["K.%s.mark" % ptr] = C_kruskal(ptr, "eq", mark=True)
    for kind in ("step", "len"):
        CANDS["G.%s.%s" % (ptr, kind)] = C_gap(ptr, kind, False)
        CANDS["G*.%s.%s" % (ptr, kind)] = C_gap(ptr, kind, True)


def C_and(*names):
    fs = [CANDS[n] for n in names]
    return lambda P, Q: all(f(P, Q) for f in fs)


# (d) intersections of WQOs are WQOs (Ramsey): both pointer forests at once
for ln in ("ms", "eq", "mark"):
    CANDS["X.%s" % ln] = C_and("K.up.%s" % ln, "K.cut.%s" % ln)
for ptr in ("crit", "hi", "up2"):
    CANDS["K.%s.mark" % ptr] = C_kruskal(ptr, "eq", mark=True)
CANDS["X5.mark"] = C_and(*["K.%s.mark" % p for p in ("up", "cut", "crit", "hi", "up2")])


# (d') the copy-interval term: row r = (s, l) references the rows a..b that Copied would
# copy if r were last (a = s[-l-2], b = s[-l-1]-1; none if l+2 > len or a < 1).  T(r) is
# the ordered tree node(label r, [T(a), ..., T(b)]) (rows >= 3 only), a finite tree since
# b < r.  A pattern is compared as the Higman word of its trees, the last tree to the
# last tree (mark), trees by Kruskal.  Pullback of a WQO, so a WQO (labels: eq on bounded
# shapes, or ms).
def copy_kids(p):
    out = {}
    for i, (s, l) in enumerate(zip(*p), 1):
        if i < 3 or len(s) < l + 2 or s[-l - 2] < 1:
            out[i] = ()
        else:
            a, b = s[-l - 2], s[-l - 1] - 1
            out[i] = tuple(j for j in range(max(a, 3), b + 1))
    return out


def term_embed(P, Q, lab, le, mark=True):
    kP, kQ = copy_kids(P), copy_kids(Q)
    lP = {i: lab(s, l, i) for i, (s, l) in enumerate(zip(*P), 1)}
    lQ = {i: lab(s, l, i) for i, (s, l) in enumerate(zip(*Q), 1)}
    mA, mB = {}, {}

    def A(u, v):
        key = (u, v)
        if key not in mA:
            mA[key] = le(lP[u], lQ[v]) and higman(kP[u], kQ[v], Bf)
        return mA[key]

    def Bf(c, w):
        key = (c, w)
        if key not in mB:
            mB[key] = A(c, w) or any(Bf(c, w2) for w2 in kQ[w])
        return mB[key]

    n, m = B.length(P), B.length(Q)
    if n < 3:
        return True
    if m < 3:
        return False
    if mark:
        return Bf(n, m) and higman(tuple(range(3, n)), tuple(range(3, m)), Bf)
    return higman(tuple(range(3, n + 1)), tuple(range(3, m + 1)), Bf)


CANDS["T.copy.eq"] = lambda P, Q: term_embed(P, Q, lab_eq, le_eq)
CANDS["T.copy.ms"] = lambda P, Q: term_embed(P, Q, lab_eq, le_ms)
CANDS["XT.mark"] = lambda P, Q: CANDS["T.copy.eq"](P, Q) and CANDS["X5.mark"](P, Q)

# ------------------------------------------------------------------ spine objects
def last_chain(p):
    par = parents(p, "up")
    n = B.length(p)
    out, i = [], n
    while i:
        s, l = p[0][i - 1], p[1][i - 1]
        out.append(lab_ls(s, l, i))
        i = par[i]
    return tuple(out)


def last_tree(p):
    par = parents(p, "up")
    n = B.length(p)
    top = n
    while par[top]:
        top = par[top]
    keep = {top}
    for i in sorted(par):
        if par[i] in keep:
            keep.add(i)
    kids = collections.defaultdict(list)
    kids[0].append(top)
    for i in sorted(keep):
        if i != top:
            kids[par[i]].append(i)
    labs = {0: None}
    for i in keep:
        s, l = p[0][i - 1], p[1][i - 1]
        labs[i] = (i == n, lab_ls(s, l, i))
    return {k: tuple(v) for k, v in kids.items()}, labs


SPINE = collections.OrderedDict()
SPINE["S.last"] = lambda P, Q: le_ls(lab_ls(P[0][-1], P[1][-1], 0), lab_ls(Q[0][-1], Q[1][-1], 0))
SPINE["S.word"] = lambda P, Q: le_word(lab_word(P[0][-1], P[1][-1], B.length(P)),
                                        lab_word(Q[0][-1], Q[1][-1], B.length(Q)))
SPINE["S.chain"] = lambda P, Q: higman(last_chain(P), last_chain(Q), le_ls)
SPINE["S.tree"] = lambda P, Q: kruskal(last_tree(P), last_tree(Q),
                                        lambda a, b: a[0] == b[0] and le_ls(a[1], b[1]))



def last_tree_eq(p):
    k, labs = last_tree(p)
    for i in labs:
        if i:
            s, l = p[0][i - 1], p[1][i - 1]
            labs[i] = (labs[i][0], lab_eq(s, l, i))
    return k, labs


SPINE["S.chain.eq"] = lambda P, Q: higman(
    tuple(lab_eq(P[0][i - 1], P[1][i - 1], i) for i in chain_idx(P)),
    tuple(lab_eq(Q[0][i - 1], Q[1][i - 1], i) for i in chain_idx(Q)), le_eq)
SPINE["S.tree.eq"] = lambda P, Q: kruskal(last_tree_eq(P), last_tree_eq(Q), le_eq)
SPINE["S.X.eq"] = lambda P, Q: CANDS["X.eq"](P, Q)
SPINE["S.X.mark"] = lambda P, Q: CANDS["X.mark"](P, Q)
SPINE["S.X5.mark"] = lambda P, Q: CANDS["X5.mark"](P, Q)
SPINE["S.XT.mark"] = lambda P, Q: CANDS["XT.mark"](P, Q)


def chain_idx(p):
    par = parents(p, "up")
    i, out = B.length(p), []
    while i:
        out.append(i)
        i = par[i]
    return out

# ------------------------------------------------------------------ starts
def long_tapes():
    import i1_deep_requests as D
    import bo_first_limit_uniform as U
    out = [("P_START", B.P_START), ("P_INIT", B.P_INIT), ("P_PRIME", B.P_PRIME),
           ("P_BO", B.P_BO), ("P_EPS0_FIG", B.P_EPS0_FIG), ("P_EP", B.P_EP),
           ("P_FIG18", B.P_FIG18),
           ("compact2", D.mk(D.compact(2))), ("block", D.mk(D.BLOCK)),
           ("tape(flat1,1)", D.mk(D.tape(D.flatTerm(1), 1))),
           ("tape(flat1,2)", D.mk(D.tape(D.flatTerm(1), 2))),
           ("BOstage2", U.recursive_limit(2)), ("BOstage3", U.recursive_limit(3)),
           ("paired3", U.paired(3))]
    return [(n, p) for n, p in out if B.is_blp(p)]


def starts(K):
    out = []
    for k in range(1, K + 1):
        for p in patterns(k):
            out.append(("census%d:" % k + B.show((p[0][2:], p[1][2:])), p))
    return out + long_tapes()


# ------------------------------------------------------------------ search
def explore(name, p0, cands, depth, maxlen, mode, budget, first, stats, onecall):
    """DFS over call paths (mode raw) or cut paths (mode spine)."""
    nodes = [0]

    def kids(p):
        ch = calls(p)
        if mode == "raw":
            return ch
        if mode == "mnf":
            # M collapsed: compare only M-normal patterns (M is rank-preserving)
            out = []
            for op, q in ch:
                k = 0
                while B.case(q) == "M" and k < 400 and B.length(q) <= 3 * maxlen:
                    q = B.M(q)
                    k += 1
                if B.case(q) != "M":
                    out.append(("%s+M%d" % (op, k) if k else op, q))
            return out
        out = []
        n = B.length(p)
        if B.case(p) not in ("M", "limit"):
            return []
        seen = set()
        for op, q in ch:
            for k in range(n, B.length(q) + 1):
                r = (q[0][:k], q[1][:k])
                if r in seen or not stable(r):
                    continue
                seen.add(r)
                out.append(("%s|cut%d" % (op, k), r))
        return out

    path, ops = [p0], []

    def go():
        if nodes[0] >= budget or len(path) > depth:
            return
        p = path[-1]
        if B.length(p) > maxlen:
            return
        for op, q in kids(p):
            nodes[0] += 1
            if nodes[0] >= budget:
                return
            for cn, f in cands.items():
                for i in range(len(path) - 1, -1, -1):
                    P = path[i]
                    if B.length(P) > B.length(q) and not cn.startswith("S."):
                        continue
                    stats[cn][0] += 1
                    if f(P, q):
                        stats[cn][1] += 1
                        j = len(path)
                        chain = ops[i:] + [op]
                        if i == j - 1:
                            onecall[cn][op.split("|")[0]] += 1
                        key = (j - i, B.length(P) + B.length(q))
                        old = first.get(cn)
                        if old is None or key < old[0]:
                            first[cn] = (key, name, chain, P, q)
                        break
            path.append(q)
            ops.append(op)
            go()
            path.pop()
            ops.pop()

    go()
    return nodes[0]


def report(first, stats, onecall, cands):
    for cn in cands:
        s = stats[cn]
        print("\n==", cn, ": %d embeddings / %d ancestor pairs tested" % (s[1], s[0]))
        if onecall[cn]:
            print("   one-call hits by op:", dict(onecall[cn]))
        if cn not in first:
            print("   none found")
            continue
        (gapn, _), name, chain, P, Q = first[cn]
        print("   start:", name)
        print("   chain (%d calls):" % gapn, ".".join(chain))
        print("   P:", B.show((P[0][2:], P[1][2:])))
        print("   Q:", B.show((Q[0][2:], Q[1][2:])))


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "raw"
    if mode == "one":
        K = int(sys.argv[2]) if len(sys.argv) > 2 else 3
        one_call(K)
        return
    depth = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    maxlen = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    K = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    budget = int(sys.argv[5]) if len(sys.argv) > 5 else 4000
    cands = SPINE if mode == "spine" else CANDS
    if len(sys.argv) > 6:
        keep = sys.argv[6].split(",")
        cands = collections.OrderedDict((k, v) for k, v in cands.items() if k in keep)
    first, stats = {}, collections.defaultdict(lambda: [0, 0])
    onecall = collections.defaultdict(collections.Counter)
    tot = 0
    for name, p in starts(K):
        if mode == "spine" and not stable(p):
            continue
        if mode == "mnf":
            k = 0
            while B.case(p) == "M" and k < 400:
                p = B.M(p)
                k += 1
            if B.case(p) == "M":
                continue
        tot += explore(name, p, cands, depth, maxlen, mode, budget, first, stats, onecall)
    print("mode", mode, "depth", depth, "maxlen", maxlen, "K", K, "nodes", tot)
    report(first, stats, onecall, cands)


def one_call(K):
    """For every start and every single call P -> Q (E indices 1..3), which candidates
    have P embedded in Q.  Also all calls along the bounded raw tree are not needed for
    the one-call lemma: this is the base case."""
    cnt = collections.defaultdict(collections.Counter)
    tot = collections.Counter()
    ex = {}
    for name, p in starts(K):
        for op, q in calls(p, (1, 2, 3)):
            o = op[0] if op[0] != "E" else "E"
            tot[o] += 1
            for cn, f in CANDS.items():
                if f(p, q):
                    cnt[cn][o] += 1
                    ex.setdefault((cn, o), (name, op, p, q))
    print("single calls by op:", dict(tot))
    for cn in CANDS:
        print(cn, dict(cnt[cn]))
        for o in "dsME":
            if (cn, o) in ex:
                name, op, p, q = ex[(cn, o)]
                print("   %s  e.g. %s: P=%s  Q=%s" % (op, name.split(":")[0], B.show((p[0][2:], p[1][2:])),
                                                    B.show((q[0][2:], q[1][2:]))))


if __name__ == "__main__":
    main()
