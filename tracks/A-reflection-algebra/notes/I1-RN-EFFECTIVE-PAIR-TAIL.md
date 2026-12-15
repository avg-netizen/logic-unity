# I1 — Effective comparison on original one-pair-prefix codes

2026-12-14. Completed task. Candidate A / original pure-R₂ finite-code correspondence.

## Result and exact domain

The new fragment consists of every original code `c` satisfying
`OriginalProblems.Patterns.pattern 2 c` and `PairTailCode c`.
Writing `N = size c`, the structural predicate requires some `s` with:

- `s + 1 < N`, and a required proper row-two edge `s → s+1`;
- every required row-two edge is diagonal or that single adjacent pair;
- every required row-one edge is forward and either ends at an index at most
  `s+1` or is diagonal.

Thus the active prefix has `s` points before the pair. Its row-one
requirements may be any valid forward pattern, including arbitrary weakening
of the full chain used by ordinary wrappers. The `N-(s+2)` later points have
no proper positive resemblance requirements. A separate theorem proves the
pair position unique.

The convention is **positive covering** in the original bit-coded interface.
The value is the original **unmarked least maximum**, with no interior point
designated as its replacement. Additional semantic relations in a covering
are permitted; exact signed-diagram realization is not claimed.

For any actual pure-R₂ presentation `rows`, put `T = firstTarget rows`.
The main semantic theorem is:

```lean
pairTail_canonical
  (hR : presents (· ≤ 2) false rows)
  (hc : pattern 2 c)
  (hs : PairTailShape c s) :
  canonicalValue 2 c = firstTarget rows + ((size c - (s + 2) : ℕ) : Ord)
```

`pairTail_valueIs_pure` proves the original `valueIs` specification at the
same ordinal. No independent assumption that a proper row-two pair exists is
needed: validity supplies an original cover, and the required adjacent edge
inside it supplies such a pair.

## Proof idea and dependency boundary

The upper bound uses the existing simultaneous first-pair theorem and
`wrapped_cover_at_firstPair`. Its prefix is a full forward row-one chain, so
it covers every permitted row-one weakening. A general `finiteTailMap`
extends the prefix by consecutive ordinal successors.

The lower bound holds for every positive cover. Its required row-two target
is at least `T`. The proved finite-gap law
`strictMono_add_offset_le` charges one ordinal successor for each later
carrier step. Consequently the cover's maximum is at least
`T + (N-(s+2))`, and the constructed cover attains this bound.

Dependencies are the previously verified `RnCodedMinima`,
`RnWrappingMinima` / `RnFirstPairMinima` / `RnAncestorSupply` chain and the
original Lineages finite-code APIs. The original order-two value bridge
discharges coverability and identifies the original canonical unmarked value.
The explicit encoder uses `Proofs.N61.encodeMatrix`; the proof does not alter
its bit convention. There is no numerical hypothesis identifying `T`, and no
global identification of ArithmeticR1 with semantic pure R₁.

## Effective comparison, with recognition kept separate

`pairTailCodeTest` is a primitive-recursive Boolean recognizer of
`PairTailCode`. It checks only the structural fragment; original validity
remains the independent `pattern 2 c` condition.

`pairTailLE`, `pairTailEQ`, and `pairTailLT` are primitive-recursive
Boolean functions on the **original natural-number codes**. On every valid
code in the claimed domain their specifications are respectively comparison
of `canonicalValue 2` by ≤, =, and <. Their implementations read the finite
bit matrices and compare the finite tail lengths. They contain no ordinal
evaluation or noncomputable ordinal choice.

The adjacency scans use the bound `size c - 1`, so irrelevant stored bits
whose endpoints lie outside the carrier cannot affect the comparator. The
structural recognizer has its own primitive-recursion proof; correctness of
ordinal comparison is supplied by the semantic value formula.

## Complete range and a concrete encoder

`encodePairTail m n` is an executable original finite-code construction:
`m` ancestor points, the adjacent proper pair, and `n` free successors.
Its row-one relation is the full forward relation on the active prefix, with
diagonals everywhere; row two has diagonals and exactly the adjacent pair.
Theorems prove original validity and admission for every `m,n`.

`pairTail_value_range` proves equality of the **entire** admitted value range
with `{T+n | n : ℕ}`, in both directions. Every value in the admitted domain
has that form; every such value is attained by `encodePairTail 0 n`.
`pairTailValueOrderIso` then gives an actual order isomorphism

```lean
(canonicalValue 2 '' {c | pattern 2 c ∧ PairTailCode c}) ≃o Set.Iio (ω : Ord)
```

The result is exact completeness for this domain, not merely cofinality.
`canonical_pairTail_normalize` gives an explicit representative of each
value class. `canonical_encodePairTail_succ` proves that adding a free point
acts by ordinal successor.

`pairTail_comparison_contract` bundles original unmarked value correctness,
a verified computable comparator on all valid admitted codes, and the exact
order type ω of the complete value range. Its hypotheses and domain are
explicit. It is a restricted-domain II-3 result, not the full order-two II-3
contract or a new proof of the register's general order-two classification.

## Candidate A connection

The source family is the existing `U` syntax

```lean
candidatePairTail m n = U.rep n (wrap m pEp) .nil
```

and its actual original-code encoder is
`encodeCandidatePairTail m n = encodePairTail (m+1) n`.
The established rank theorem gives source rank `ε₀+n`; the target value is
`T+n`. `candidatePairTail_compare` proves source-rank comparison equivalent
to target unmarked-value comparison for every pair of parameters.
`candidatePairTail_test` shows that the executable code comparator computes
this source comparison. Wrapper depth is invisible to both scalar values.
This supplies a concrete code adapter for the previously structural wrapper
and free-tail family; the arbitrary-prefix code domain is larger than the
literal source family.

## Public interfaces and verification

Files:

- `lean/LogicUnity/CrossRepo/RnEffectivePairTail.lean`
- `lean/LogicUnity/CrossRepo/RnEffectivePairTailCompare.lean`
- `lean/LogicUnity/CrossRepo/RnEffectivePairTailRange.lean`
- `lean/LogicUnity/CrossRepo/RnEffectivePairTailAudit.lean`

The focused audit imports the final range module, checks eight typed
interfaces/examples, and prints the transitive axioms of all 54 theorem and
definition declarations in the three substantive modules. Six bounded
executable checks cover recognition, rejection of the empty code, strict
comparison, and equality across different ancestor counts. Their outputs are
`true, true, false, true, true, false`.

The three substantive modules and the audit compile with
`/tmp/logic-unity-rn-toolchain-20261214/bin/lean` through the inspected
`/tmp/check-rn-continue-one-20261214.py` helper. This is a focused rebuild,
not a full-project rebuild. All printed transitive axiom sets are contained
in `{propext, Classical.choice, Quot.sound}`. No `sorry`,
`native_decide`, or new axiom occurs in the new modules. The first-pair
calibration lane independently reviewed the semantic proof, code boundaries,
comparison scan bounds, and complete-range argument without finding a
mathematical flaw.

An independent final rebuild also runs the enforced gate
`lean/verification/i1/RnEffectiveComparisonAudit.lean`. It checks all **126
theorem and definition declarations**, including generated declarations in
the task namespace, and **21 required public interfaces**. All five commands
finish without warnings or errors. The receipt
`lean/verification/results/rn-effective-pair-tail-20261214.json` records frozen
source hashes, exact commands, the eight typed examples, and all six expected
executable outputs. This enforced gate rejects an unexpected transitive axiom
rather than relying only on printed axiom lists.

## Remaining boundary and programme implications

This closes all three value/comparison/range obligations on a precisely
recognized infinite domain of original codes. It converts symbolic first-pair
minima into effective comparison without first calculating the first pair.

It does not compare arbitrary common-top diagrams, multiple proper row-two
sources or targets, or tails carrying new proper relations. It does not compute
the individual ancestor minima, identify `T` numerically, or claim exact
signed realizations for the arbitrary weakened prefixes. Extending the scalar
normal form beyond `T+n` requires new semantic data or a larger compositional
law. General limit-row placement, the complete order-three quotient, actual
core extraction, WQO transfer, and moving-embedding semantics remain separate
programme obligations.
