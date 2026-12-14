# I1 component 5: coverings on normalized patterns (draft)

2026-12-14 · Claude subagent (coverings lane, positive direction). Candidate A.
Follows A-R993 (`notes/A-R993.md` and its addendum), which showed that the realization
covering `Covers` is not a WQO and not rank-monotone on arbitrary valid patterns.

Lean: `lean/LogicUnity/CrossRepo/NormalizedCoverings.lean`. The module was built with
`lake build LogicUnity.CrossRepo.NormalizedCoverings`. It has no `sorry` and no
`native_decide`, and every theorem uses only the standard axioms (propext,
Classical.choice, Quot.sound).
Script: `code/i1_normalized_coverings.py`. It imports `blp`, `forest_rank`,
`i1_wqo_coverings` and `i1_small_census` but does not modify them. The Gemini scripts in
`_Inbox/.../processed/` were not edited.

Grades: **PROVED** means checked in Lean. **EXECUTED** means a bounded computation.
**CONJECTURE** means a claim that has not been checked.

## Classes

* **LRN** (last-row normalized): the last row is a root `(0,1,2,n,n+1)/2` or a limit row
  `(0,1,2,a,n,n+1)/3`.
* **HN** (hereditarily normalized; `HN` in Lean): every row above the base is such a
  node row with `3 ≤ a ≤ i−1`. This is the same as a pointer list `u_1..u_k`, where each
  `u_i` is 0 or points to an earlier node. There are k! such patterns with k nodes. The
  forest patterns are the depth-first lists.
* **NoM** (M-free): no pattern reached by deletions and `E`-terms is in Qi's transient
  (`M`) case. Non-copyable "del" rows are allowed. In the script the class is
  "no prefix is in case M". The script also checks that the class is closed under `E` on
  1,756 E-terms, with no exception.

## 1. The first non-forest HN pattern

X = (0,1,2)/1 (0,1,2,3)/1 (0,1,2,3,4)/2 (0,1,2,4,5)/2 (0,1,2,3,5,6)/3 (pointers 0,0,1).

`E(X,m)` is the forest pattern with 2^(m+1) roots. The block of rows 3..4 is two roots,
and each round doubles it.

**rank X = ω: PROVED** (`rank_X`, via `Eiter_block`; `hn_X`). It is also EXECUTED: the
script computes E-terms of rank 2, 4, 8, …, 64.

## 2. Monotonicity tests (EXECUTED)

### HN, k ≤ 6 nodes (length ≤ 8)

* Over all 873 patterns, `Covers` between HN patterns of length ≤ 6 is exactly the prefix
  relation (153 pairs).
* There are 3,885 prefix pairs where both ranks are known, and **0 violations**.
* Exact ranks: 252 of 720 at k = 6. The rest are inferred or unknown.
* The exact closed-block rule: if the last pointer goes to t, and the nodes t..k−1 point
  only to 0 or inside that block, then rank = r(head) + ω^(e+1), where e is the leading
  exponent of the relocated block's rank. Paper argument: E copies the block 2^m times,
  and the rank is additive over blocks that point to nothing outside themselves. The
  E-term formula was checked on 2,876 E-terms.
* Non-closed blocks are inferred.

### LRN: fails

**First violation: at length 5, same length.** P₂·root (rank ω^ω+1) covers into Q₁·root
(rank 1) by the identity.

* This is **PROVED**: `lrn_not_rank_monotone`. The pair is A-R993's `covers_rank_gap`
  with a root row added to both sides.
* Gemini's test (shorter P into length 5) did not test same-length pairs.

At length 6 (16,128 LRN patterns, 3,103 ranked):

* Shorter P into Q: 6,238 cover pairs, 104 violations (100 exact).
* Same length: 164 violations (160 exact).
* Smallest shorter-into-longer example (EXECUTED, exact):
  * P = two roots, rank 2.
  * Q = base (0,3,4)/1 (0,1,2,3,4,5)/2 (0,1,2,4,5,6)/2 (0,1,2,6,7)/2, rank 1.
  * P's rows land inside the transient rows (0,1,2,3,4,5)/2 and (0,1,2,4,5,6)/2.
  * The M-chain of Q's fourth row collapses them; the rank 0 below the root comes from
    a long del/M derivation.

### NoM

* Length ≤ 6, full census (9,759 patterns at length 6): 40,440 shorter-into-6 cover pairs
  (10,188 not prefixes) and 1,297 same-length pairs. **0 violations.**
* Length 7, seeded sample of 3,000 (2,279 ranked): **3 exact violations.**
* Simplest violation, **PROVED** (`noM_covers_not_rank_monotone`):
  * P₇ = the chain of 3 nodes (rank ω^ω).
  * Q₇ = base (0,1,2,3,4)/2 (0,1,2,3,4,5)/3 (0,3,5,6)/1 (0,1,3,4,5,6,7)/3 (0,1,2,4,5,6,7,8)/3 (rank ω).
  * Q₇'s case sequence is del, del, del, then limit (`Q₇_prefix_cases`).
  * P₇'s last row lands inside Q₇'s non-copyable last row, which the rank deletes.

## 3. Diagnosis and positive results

All violations have the same cause: a row of P lands inside a row of Q that Qi's
recursion discards. That row is either transient (removed by `M`) or non-copyable
(removed by the deletion case). Deletion rows are enough to cause this: no `M` step is
needed. The rank only "sees" node rows and the recursion's own descendants.

**Prefix monotonicity: PROVED in general for classes without transient steps.**

* `prefix_mono`: let C be closed under deleting the last row and under the `E`-terms of
  limits, with no member of C in the transient case. Then every prefix P of Q ∈ C (with
  |P| ≥ 2) has rank P ≤ rank Q.
* Proof: induction on Q's rank derivation. In the limit case, dropLast Q is a prefix of
  `E(Q,1)` (`E_prefix`).
* `noM_prefix_mono`: the same result for the reachability-defined class NoM.

**HN: PROVED.**

* `hn_dropLast`, `hn_E`, `hn_case`: the shifted copy of a node row is a node row
  (`hn_Estep`), so HN is such a class.
* `hn_covers_prefix`: on HN the covering map is forced to be the identity. The base row
  (0,1,2,3)/1 pins f(3) = 3, and each node row forces f(i+1) = f(i)+1. So `Covers` equals
  prefix on HN.
* **`hn_covers_rank_mono`: `Covers` is rank-monotone on hereditarily normalized patterns**
  (whenever both ranks exist; HN rank existence is not proved).

**Would a refined covering repair it?**

* A "live" covering only lets P rows land in base or node rows of Q (`exp_live`).
* EXECUTED on NoM: 12,993 live covers into length 6 and 5,281 into the sampled length 7,
  with 0 violations. But there were also 0 non-prefix pairs.
* So on these data, the live refinement collapses to the prefix relation. In that form it
  is the proved `noM_prefix_mono`, not a genuinely new covering.

Consequence for component 5: on HN, `Covers` is the prefix order. That order is trivially
a WQO only up to the choice of pointers; it is not a WQO in general, because A-R993's
antichain `A n` is made of forest patterns, which are HN. So the monotone fragment is
structurally rigid.

**CONJECTURE:** a covering that is both rank-monotone and non-trivial on Candidate A has
to act on the forest or pointer structure (Kruskal-type embeddings of the HN pointer
forest, as in `rank_mono_emb` for forests). It cannot act on literal rows.

**Next test:** is `Emb` on HN pointer forests rank-monotone? For non-depth-first lists
the rank is not the forest ordinal. Example: X has rank ω, but its sorted forest has
rank ω+1.

## Reproduce

```
cd tracks/A-reflection-algebra/code
PYTHONPATH=. python3 i1_normalized_coverings.py target
PYTHONPATH=. python3 i1_normalized_coverings.py hn 6        # ~1 min
PYTHONPATH=. python3 i1_normalized_coverings.py lrn 6 400   # ~40 s
PYTHONPATH=. python3 i1_normalized_coverings.py mf 6 400    # ~45 s
PYTHONPATH=. python3 i1_normalized_coverings.py mfsample 7 3000 400
PYTHONPATH=. python3 i1_normalized_coverings.py live 6 ; ... live 7 3000
```

Ranks marked inferred (a limit read off E(1..3) or E(1..4)) are never counted as exact.
