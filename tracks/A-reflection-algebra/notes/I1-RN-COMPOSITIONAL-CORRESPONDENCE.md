# Serial unit correspondence and complete comparison on its image

2026-12-14. Completed task: an explicit Candidate A unit-forest encoder with
arbitrarily many proper row-two targets, an original-code comparison algorithm,
and the exact order type of the complete admitted value range.

## Result and exact domain

Let `ms` be a nonempty list of natural numbers and let `n` be a natural number.
The source `RnCompositionalSource.source ms n` consists of one ordinary wrapper
of `pEp` for each list entry, followed by `n` leaf roots. The list is a stack:
cons appends a wrapped root to the right of the already represented unit
prefix. The new root is inserted before the terminal leaf tail. It is not an
operation that appends a unit after an arbitrary existing nonempty leaf tail.

Writing `k = ms.length`, the existing Candidate A unit-forest valuation and
rank theorem give

    U.t (source ms n) = ε₀ * k + n,
    HasRankU (source ms n) (ε₀ * k + n).

All these forests satisfy the existing hereditary `NoEmptyUnit` restriction.
For a singleton list, the source is exactly the earlier ordinary-wrapper
family followed by a finite leaf tail. The formal source language is the
existing `TrackA.UnitForest.U` calculus and its `HasRankU` relation. This task
does not add a general translation from arbitrary literal `RawBLP` tapes;
UnitForest's general Lemma M bridge remains outside its formal statement.

The encoder is executable:

    encode ms n = serialCode ms.length n.

It normalizes away the ordinary-wrapper multiplicities. Thus it is not a
literal injection of every source node into the target carrier. Rank and
value invariance justify that choice on the stated class. Every positive
unit count occurs, for example by taking a list of that length filled with
zero wrapper counts.

The target has `3*k+n` ordered points. For every `b < k`, the block
`3*b, 3*b+1, 3*b+2` has the full forward row-one chain and the proper row-two
edge

    3*b+1 <₂ 3*b+2.

Row two also has its diagonal. The final `n` points require only diagonal
rows. No positive resemblance edge crosses a block boundary. The code is
constructed in the original numerical bit-matrix format by
`Proofs.N61.encodeMatrix`; `serialCode_pattern` proves the original
`pattern 2` axioms. For `k ≥ 2` the proper row-two targets are distinct, so
this family is beyond the common-top fragment and its isolated-tail closure.

All covering claims use the original positive-cover convention. An absent
edge is not a negative relation. The value is the greatest image, with no
root or interior coordinate designated:

    V(k,n) = canonicalValue 2 (serialCode k n).

Every nonempty serial code has an actual positive cover in every pure-R₂
presentation. This is discharged by the existing original-code coverability
interface; no independent supply of unbounded pairs or numerical first-pair
witness is assumed.

## Constructor and comparison laws

Let `T_k = V(k,0)` for positive `k`. The proved laws are

    V(k,n) = T_k + n,
    T_1 = firstTarget rows,
    T_k + n < T_l                 whenever 0 < k < l,

and consequently

    V(k,n) < V(l,m)  iff  k < l or (k = l and n < m),
    V(k,n) = V(l,m)  iff  k = l and n = m.

The target scalar of every singleton source is therefore exactly the
previously proved symbolic ordinary-wrapper value `firstTarget rows + n`.
The leaf constructor acts by ordinal successor. Adding a unit block moves
to the next comparison block, beyond every finite tail of the preceding
one. No numerical formula for `T_k` is used or asserted.

The source rank comparison has exactly the same finite key. In particular,
`rank_value_lt_iff` and `rank_value_eq_iff` prove preservation and reflection
of strict comparison and equality for the entire stated source class.
This supplies a transformed rank/value correspondence; it does not identify
Candidate A rank numerically with the target maximum.

## Why the comparison proof works

The proof uses general semantic laws rather than a finite census.

1. A cover of a longer terminal tail restricts to a cover of each shorter
   tail. Strict increase then makes their least maxima strictly ordered.
2. A cover of a later unit count contains the earlier unit prefix followed
   by another proper second-row pair. The new pair's source is a limit
   ordinal by `strict_row_source_isLimit`.
3. If `p` is the preceding block's top and `c` is that new source, then
   `p < c` implies `p+n < c` for every finite `n`. Restrict the earlier unit
   prefix and append the labels `p+1,...,p+n`. This constructs a cover of
   the earlier code below the new source and hence below the later maximum.
4. Apply this construction to a cover attaining the later original value.
   This proves the cross-block strict inequality for arbitrary counts and
   arbitrary finite tails.
5. The exact tail law follows from the same explicit successor labeling
   for the upper bound and induction using strict tail comparison for the
   lower bound.

The `Realizes` predicate in `RnCompositionalComparison` only reindexes the
original cover on the explicit `Fin (3*k+n)` carrier. The two adapter lemmas
`realizes_of_covers` and `covers_of_realizes` keep the original cover relation,
and `value_attained` / `value_le` keep its original unmarked specification.

## Effective original-code contract and complete quotient

`RnCompositionalAlgorithm.admit` recognizes exactly

    { c | there are k > 0 and n with c = serialCode k n }.

This is the exact numerical encoder image. Codes with unused extra bits,
other redundant representations, or merely isomorphic finite structures
are not silently included. The recognition procedure tries candidate unit
counts below `size c + 1`, reconstructing the corresponding original code.
Both this reconstruction and the bounded search are proved primitive
recursive. The finite size bound is the stopping condition; no open-ended
search is involved.

`test : ℕ × ℕ → Bool` accepts two original numerical codes. It uses the same
bounded reconstruction and compares their recovered finite keys. Theorems
`primrec_test`, `computable_test`, and `test_spec` establish, on every pair
of admitted codes,

    test (c,d) = true  iff  canonicalValue 2 c ≤ canonicalValue 2 d.

Thus structural admission and ordinal-value comparison are separate proved
interfaces. This is a computability result; no efficient complexity bound
is claimed for the original bit encoding.

`RnCompositionalRange.serialImageValueOrderIso` identifies the complete
value range with `Iio (ω*ω)`. It maps the value of `(k,n)` to the position
`ω*(k-1)+n`. Every position below `ω²` occurs, by the finite quotient and
remainder decomposition below `ω*ω`; uniqueness follows from the comparison
law. This proves exact range completeness, not only a cofinal image.

Two bundled endpoints record all three restricted II-3 obligations:

- `serial_comparison_contract` provides original `valueIs` for every
  admitted code in each pure-R₂ presentation, the verified computable
  comparator on all admitted inputs, and the exact complete value quotient
  of order type `ω²`.
- `serial_original_contract` provides the same admitted-domain obligations
  in an actual original all-row presentation. It reuses the canonical
  original values and `canonicalValue_spec`; the pure-R₂ value agreement
  comes through the existing `OrderTwoSourceBridge` dependencies.

Neither theorem claims the unrestricted `OriginalProblems.Patterns.ii3 2`
contract. The larger Lineages order-two result is not re-proved here. The
advance is a complete effective fragment tied to an actual Candidate A
constructor class.

## Public interfaces and dependencies

| Module | Main interfaces |
|---|---|
| `RnCompositionalSource` | `source`, `source_rank`, `noEmptyUnit_source`, `source_singleton`, `cmp_lt_iff`, `cmp_eq_iff`, `cmp_gt_iff` |
| `RnCompositionalCode` | `first`, `second`, `serialCode`, `serialCode_pattern`, `serialCode_coverable`, `value`, `value_spec` |
| `RnCompositionalComparison` | `Realizes`, the exact cover adapters, `value_lt_iff`, `value_eq_iff`, `value_le_iff`, `encode`, `rank_value_lt_iff`, `rank_value_eq_iff`, `value_tail_eq`, `value_unit_gap`, `value_one_tail` |
| `RnCompositionalAlgorithm` | `primrec_serialCode`, `primrec_encode`, `admit_spec`, `admit_pattern`, `primrec_admit`, `primrec_test`, `test_spec`, `serial_comparison_contract`, `serial_original_contract` |
| `RnCompositionalRange` | `position_surjective`, `serialValueOrderIso`, `serialImage_value_range`, `serialImageValueOrderIso` |

The source rank calculation uses `UnitForest.theorem_J` and ordinary
omega-power fixed-point invariance. Code existence uses
`RnCodedMinima.code_coverable_of_pattern`, ultimately the original
order-two semantic interface. The comparison proof uses source limitness,
strict finite order, and scalar minimum attainment. The primitive-recursive
proof uses the existing finite matrix and bit-packing APIs. It does not
execute or approximate ordinal minima.

The independent `RnCompositionalMinima` bridge connects these flat original
codes to the general serial-minima calculus, so the same targets also have
simultaneously attained, unique pointwise least positive covers. That
vector theorem is stronger than the scalar comparison result and has its
own public interfaces and verification in the associated completed task.

## Verification

Focused Lean rebuilds of the source, code, comparison, range, and algorithm
modules completed successfully with the continuation compiler and isolated
build overlay. The final printed transitive axiom sets contain only
`propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `native_decide`,
or new axiom was introduced. The associated enforced combined namespace
audit and its receipt are stored under `lean/verification/`; this is a
focused dependency rebuild, not a full-project rebuild.

The independent final gate `verification/i1/RnCompositionalAudit.lean`
freshly rebuilds all six substantive modules, including the minimum-vector
bridge. It enforces the permitted transitive axioms for all **266 theorem
and definition declarations**, including **213 theorem declarations**, and
checks **99 required interfaces**, **20 typed examples**, and **six bounded
executable cases**. All seven compile commands finish without errors or
warnings. Frozen source hashes, exact commands, and executable outputs are
recorded in `verification/results/rn-compositional-correspondence-20261214.json`.
Independent read-only review of the construction, comparison, complete
range, and all-cover minimum transport found no mathematical or contract flaw.

## Remaining boundary and programme consequence

This task advances components 3 and 6 of I1-PROGRAMME: the source class has
an explicit original-code encoder, multiple proper row-two targets,
constructor laws, actual realizability, a complete comparison algorithm,
and a fully described value quotient. Wrapper normalization is explicit
and is justified only for this class; it is not a theorem that every
correspondence must normalize all source syntax.

Still open are arbitrary unit interactions, row-one requirements crossing
block boundaries, nested or general limit-row placement, E-compatibility,
and an encoder for the whole Candidate A language. The A-R1006 extent
continuity obstruction has not been bypassed or assumed away. Numerical
identification of the individual `T_k` and of the complete minimum vectors
also remains open. These results neither identify all actual rows or the
intrinsic core nor supply WQO/strength transfer, reflection-theory
reductions, moving-embedding semantics, iteration/comparison, or
large-cardinal calibration for the full I-1 programme.
