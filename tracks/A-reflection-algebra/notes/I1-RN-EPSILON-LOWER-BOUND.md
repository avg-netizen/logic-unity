# I1-RN-EPSILON-LOWER-BOUND — an unconditional epsilon barrier

2026-12-14. Candidate A / Rₙ correspondence. Continues
[I1-RN-LOW-CHAINS.md](I1-RN-LOW-CHAINS.md),
[I1-RN-INITIAL-REDUCT.md](I1-RN-INITIAL-REDUCT.md), and
[I1-RN-GAP-REDUCTION.md](I1-RN-GAP-REDUCTION.md).

**Completed result.** For any pure-R₂ presentation, every proper pair c<₂b
satisfies

```text
ε₀ < c,     ε₀+ω ≤ c,     ε₀+ω+1 ≤ b.
```

These are theorems from the recursive semantics, with no first-pair
arithmetic supplier. Every coverable finite positive diagram therefore
has least maximum below ε₀ or at least ε₀+ω+1. In particular ε₀,
ε₀+1, and the previously established ε₀ forest-extent limit cannot be
such a least maximum. The full numerical Wilken pair remains open.

**Grade:** all 15 public declarations in
`lean/LogicUnity/CrossRepo/RnEpsilonLowerBound.lean` compile with the
pinned Lean 4.32.0-rc1 compiler, without warnings. The six displayed
transitive axiom checks report only `propext`, `Classical.choice`,
and `Quot.sound`. No `sorry` or `native_decide`.

## 1. Completed semantic obstruction

For every positive actual ordinal c≤ε₀, the semantic pure-R₁ relation
does not have cofinal incoming predecessors below c:

```text
¬ ∀ p<c, ∃ x<c, p<x ∧ PureR1.R1 x c.
```

This result has no ordinal-reach supplier. It follows from the existing
checked pure-R₁ endpoint calculator and a new ordinal descent argument.
The five declarations establishing it in
`lean/LogicUnity/CrossRepo/RnEpsilonLowerBound.lean` have been compiled with
the pinned Lean 4.32.0-rc1 compiler. Their displayed axiom dependencies are
only `propext`, `Classical.choice`, and `Quot.sound`.

### Final-exponent descent

Write l(a) for the final CNF exponent of a normal notation a, and H(a)
for its pure-R₁ endpoint. The existing calculator proves

```text
H(a) = a + P(l(a)) < a + ω^l(a).
```

If a<b and a≤₁b, then b≤H(a) by `endpoint_semantic`.
Suppose instead that l(a)≤l(b). Since b is divisible by its final
principal monomial, the existing `principal_rounding` theorem gives

```text
a + ω^l(a) ≤ b.
```

These inequalities contradict one another. Therefore every proper
semantic pure-R₁ edge between normal notes satisfies

```text
l(b) < l(a).
```

The new theorem is `lastExponent_lt_of_strict_pureR1`. Its rank is an
actual ordinal; no finite bound on the lengths of all possible chains is
asserted.

### Actual ordinal coverage

`exists_note_of_lt_epsilon` proves that every actual α<ε₀ has a normal
note. Choose a larger forest weight in the verified cofinal
`PhiW (2^(m+1)-1)` subsequence, then apply the calculator's
`exists_nonote_repr_of_lt`. This supplies notes for arbitrary semantic
witnesses, rather than treating notation syntax as the ordinal domain.

### Excluding cofinal incoming predecessors

Assume c<ε₀ has cofinal incoming predecessors. Starting with any
predecessor a<c, choose a later predecessor b with a<b<c. Right convexity
of pure-R₁ gives a≤₁b. Final-exponent descent then makes the new
predecessor strictly smaller in the ordinal rank l. Well-founded
induction on l eliminates every possible starting predecessor.

At c=ε₀, the stronger theorem `no_pureR1_predecessor_epsilon` applies:
every x<ε₀ has a normal note whose entire pure-R₁ interval ends below ε₀.
Thus no such x reaches ε₀ at all. Combining the two cases gives
`no_cofinal_pureR1_predecessors_of_le_epsilon`.

## 2. Completed numerical and finite-extent laws

### Excluding all sources at or below ε₀

`epsilon_lt_second_source` proves ε₀<c for every c<b with
`rows 2 c b`, assuming only `presents (· ≤ 2) false rows`.

The proof uses well-founded induction on a hypothetical source c≤ε₀.
The induction hypothesis excludes every smaller proper source. If
a proper row-2 pair had target below c, its source would be smaller
still, contradicting that hypothesis. Therefore
`PairTargetsAbove rows c` holds at this induction step.

The closed initial-reduct law now identifies row 1 through target c
with semantic pure-R₁. The upstream theorem
`Proofs.N61.strict_higher_incoming_rowOne` supplies cofinal incoming
row-1 predecessors below every proper row-2 source. Their transferred
pure-R₁ relations contradict §1. This is a proof of the numerical bound,
rather than a consequence of assuming a first-pair bound.

Proper sources are limit ordinals. Since c>ε₀ and ω divides c, principal
rounding yields ε₀+ω≤c. The strict inequality c<b then gives
ε₀+ω+1≤b. These are
`second_source_ge_epsilon_add_omega`,
`second_target_ge_epsilon_add_omega_add_one`, and the packaged
`pairTargets_epsilon_add_omega_add_one`.

### Removing the numerical premise from the weaker extent gap

Let P be a finite positive `Pat2` diagram with a cover, and let d be its
greatest index. Its `leastVal rows P d` is the least possible maximum of
a positive cover. The new `epsilon_gap_of_presents` states

```text
leastVal rows P d < ε₀  or  ε₀+ω+1 ≤ leastVal rows P d.
```

Only `presents (· ≤ 2) false rows`, coverability, and the designation
of d as greatest are hypotheses. There is no independent numerical
pair bound, low-realization theorem, or reduct-transfer supplier.

The two exact classifications are also proved:

```text
leastVal rows P d < ε₀
  ↔ every row-2 constraint of P is diagonal;

ε₀+ω+1 ≤ leastVal rows P d
  ↔ P contains a proper forward row-2 constraint.
```

The public names are `low_extent_iff_diagonalSecond_of_presents` and
`high_extent_iff_strictSecond_of_presents`.
`lowWithoutSecond_of_presents` exports the formerly assumed
arbitrary-diagram low-cover theorem independently.

### Candidate A consequences

`epsilon_and_successor_extents_excluded` excludes both ε₀ and ε₀+1
as least maxima. Thus the unit `p_ep` and the positive
`p_ep·N(0)` probe cannot preserve their original ordinal ranks as
untransformed finite positive least extents. This conclusion now
requires no literature calibration supplier.

`no_epsilon_extent_limit_of_presents` also excludes preservation of
the specific level-one forest-extent supremum

```text
sup_m forestExtent(PhiW(2^(m+1)-1)) = ε₀.
```

These conclusions concern least maxima of coverable positive diagrams.
They do not assert coordinatewise isominimality, decide arbitrary
negative diagram constraints, or refute A-R1006's transformed TP-ord
calibration. The ε₀·ω probe still requires a stronger target bound
than the one proved here.

## 3. Boundary of the full first-pair problem

The full literature calibration remains

```text
ε₀·ω ≤ source,     ε₀·(ω+1) ≤ target.
```

The standalone calculator's endpoint theorem covers every actual
target but requires a normal-note source, hence a source below ε₀.
It does not provide endpoint periodicity on the successive ε₀ blocks.
The present descent theorem therefore does not silently extend the
calculator through ε₀·ω or establish the literature's exact first pair.

A route to the full source bound is the corresponding semantic
non-cofinality theorem for 0<c<ε₀·ω. The remaining segment
ε₀<c<ε₀·ω requires a proved description of incoming pure-R₁ relations
through finite ε₀ blocks. A target-width theorem and pair-existence
theorem remain separate obligations even after that source bound.

## 4. Reused checked interfaces

- `R1Calculator.Correctness.endpoint_semantic`.
- `R1Calculator.ArithmeticLaws.principal_rounding`.
- `R1Calculator.ArithmeticBounds.principalSum_repr_lt_omega_opow`.
- `R1Calculator.SemanticBasics.R1_between`.
- `R1Calculator.NotationCoverage.exists_nonote_repr_of_lt`.
- `LogicUnity.TrackA.TowerE.iSup_PhiW_fund`.
- `LogicUnity.CrossRepo.RnExtentContinuity.toUp_weight`.
- `LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon`.
- `Proofs.N61.HigherIncoming.strict_higher_incoming_rowOne`.
- `Proofs.N61.StrictRows.strict_row_source_isLimit`.
- `LogicUnity.CrossRepo.RnGapReduction.first_iff_pureR1_upto` and its general gap/classification laws.

The semantic obstruction was compiled and recorded in this memo before
its numerical integration. The completed source induction, numerical
bounds, and finite-extent corollaries then passed the compiler together.

No upstream source or existing local SigmaPlus work was modified.

## 5. Final verification

The four-module third-round gate
`lean/verification/i1/RnFirstPairAudit.lean` passed after fresh builds of
`RnAncestorSupply`, `RnFirstPairMinima`, `RnEpsilonLowerBound`, and
`RnWrappingMinima`. It checks 58 theorem declarations transitively,
including all 15 declarations of this module and 52 explicitly required
public interfaces across the four modules.

The gate states the supplier-free numerical and finite-extent interfaces
directly, including the weaker threshold ε₀+ω+1. It also checks that
the separate wrapper result is pointwise least in the function order,
with the proper-pair existence hypothesis retained. Every build and the
gate exited successfully without warnings or errors. The only admitted
axioms are `propext`, `Classical.choice`, and `Quot.sound`.
