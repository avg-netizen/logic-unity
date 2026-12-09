"""A-R08.  Rank of forest patterns in any listing order (answers LU-A-Q8).

A *pointer sequence* is (u_1..u_k) with 0 <= u_i < i; Qi's Definition 3.14 turns any such
sequence into a blp (qi_patterns.blp_of), canonical or not.  It is *depth-first* when the
descendants of each node form an interval right after it, i.e. when it lists a forest.

Theorem O (notes/A-R08.md): for a depth-first sequence, Qi's rank of the pattern is
    o(F) = sum over the trees T of F, in the listed order, of w^(o(children of T)),
with ordinary (absorbing) ordinal addition.  The proof rests on two finite facts checked
here on every forest up to a size bound:
  (E)  if the last node k has parent t, then p.E(m) is the pattern of the forest with k
       removed and the subtree at t repeated 2^m times;
  (<)  o of that forest increases with m and stays below o(F).
"""
from __future__ import annotations

import itertools
import json
import sys

import blp as B
import qi_patterns as qp
import r1
from r1 import ONE, ZERO, add, power


def decode_pointers(p):
    """If p = blp_of(seq) for a pointer sequence, return seq; else None."""
    rows, steps = p
    if rows[:2] != ((0, 1, 2), (0, 1, 2, 3)):
        return None
    seq = []
    for i, (s, l) in enumerate(zip(rows[2:], steps[2:]), 1):
        if s == (0, 1, 2, i + 2, i + 3) and l == 2:
            seq.append(0)
        elif len(s) == 6 and s[:3] == (0, 1, 2) and s[4:] == (i + 2, i + 3) and l == 3 and 3 <= s[3] < i + 2:
            seq.append(s[3] - 2)
        else:
            return None
    return tuple(seq)


def o(seq):
    """Ordinal of a depth-first pointer sequence: ordinary sum of w^(children)."""
    kids = {0: []}
    for i, u in enumerate(seq, 1):
        kids[i] = []
        kids[u].append(i)

    def val(children):
        out = ZERO
        for c in children:
            out = add(out, power(val(kids[c])))
        return out

    return val(kids[0])


def forests(k):
    """All depth-first pointer sequences of length k."""
    def go(seq, path):
        if len(seq) == k:
            yield tuple(seq)
            return
        i = len(seq) + 1
        for d in range(len(path) + 1):          # attach to path[d-1], or root if d = 0
            yield from go(seq + [path[d - 1] if d else 0], path[:d] + [i])
    yield from go([], [])


def repeat_subtree(seq, m):
    """seq without its last node k, the block t..k-1 (t = parent of k) repeated 2^m times."""
    k, t = len(seq), seq[-1]
    head, block = seq[:t - 1], seq[t - 1:k - 1]
    out = list(head)
    for c in range(2 ** m):
        shift = c * len(block)
        out.extend(u + shift if u >= t else u for u in block)
    return tuple(out)


def theorem_O_facts(max_len, mmax=3):
    n = limits = cofinal = 0
    for k in range(1, max_len + 1):
        for seq in forests(k):
            assert qp.is_depth_first(seq)
            p = qp.blp_of(seq)
            n += 1
            if seq[-1] == 0:
                assert B.case(p) == "successor" and decode_pointers(B.delete(p)) == seq[:-1]
                assert add(o(seq[:-1]), ONE) == o(seq)
                continue
            limits += 1
            assert B.case(p) == "limit"
            vals = []
            for m in range(mmax + 1):
                want = repeat_subtree(seq, m)
                assert B.E(p, m) == qp.blp_of(want) and qp.is_depth_first(want)      # (E)
                vals.append(o(want))
            assert all(a < b for a, b in zip(vals, vals[1:])) and vals[-1] < o(seq)   # (<)
            # cofinality witness: o(E(m)) dominates the 2^m-th term of the standard
            # fundamental sequence of o(F)
            cofinal += all(vals[m] >= r1.fundamental(o(seq), 2 ** m) for m in range(mmax + 1))
    return {"forests": n, "limit_type": limits, "E(m) >= o(F)[2^m] for m<=3": cofinal}


def general_pointer_sequences(k):
    return itertools.product(*[range(i) for i in range(1, k + 1)])


def times_omega(a):
    """a * w for a > 0."""
    return power(add(a[0][0], ONE))


def value(u):
    """Rank of a pointer sequence where the proved lemmas give it, else None.
    Depth-first: Theorem O.  Last node a root: +1.  Last node pointing at a root t whose
    block t..k-1 has no pointer below t: rank(head) + rank(block) * w  (root lemma)."""
    u = tuple(u)
    if qp.is_depth_first(u):
        return o(u)
    if u[-1] == 0:
        v = value(u[:-1])
        return None if v is None else add(v, ONE)
    t = u[-1]
    block = u[t - 1:-1]
    if u[t - 1] == 0 and all(x == 0 or x >= t for x in block):
        h, b = value(u[:t - 1]), value(tuple(x - (t - 1) if x else 0 for x in block))
        if h is not None and b is not None:
            return add(h, times_omega(b))
    return None


def root_lemma_check(max_len=5, budget=20000):
    """Compare `value` with the raw recursion (suprema guessed from four terms) on every
    pointer sequence that is not depth-first."""
    import mixed
    memo = {}

    def raw(u, bud):
        if u in memo:
            return memo[u]
        bud[0] -= 1
        if bud[0] < 0:
            raise mixed.Unknown("budget")
        if qp.is_depth_first(u):
            v = o(u)
        elif u[-1] == 0:
            v = add(raw(u[:-1], bud), ONE)
        else:
            v = mixed.sup_guess([raw(repeat_subtree(u, m), bud) for m in range(4)])
        memo[u] = v
        return v

    n = covered = both = agree = 0
    for k in range(1, max_len + 1):
        for u in general_pointer_sequences(k):
            if qp.is_depth_first(u):
                continue
            n += 1
            v = value(u)
            covered += v is not None
            try:
                w = raw(u, [budget])
            except (mixed.Unknown, RecursionError):
                continue
            if v is not None:
                both += 1
                agree += v == w
    return {"not depth-first": n, "covered by the root lemma": covered,
            "also resolved by raw recursion": both, "agree": agree}


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    out = {"what": "Theorem O: rank of forest patterns in any listing order",
           "facts (forests with <= 8 nodes)": theorem_O_facts(8),
           "pointer sequences that are not depth-first (length <= 5)": root_lemma_check(5),
           "examples": {str(s): r1.show(o(s)) for s in
                        [(0, 1, 0, 3, 4), (0, 0, 2), (0, 1, 0, 3, 3), (0, 1, 1, 0, 4, 5, 6)]}}
    json.dump(out, sys.stdout, indent=1)
    print()
