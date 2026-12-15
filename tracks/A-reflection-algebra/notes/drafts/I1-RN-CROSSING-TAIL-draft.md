# I1 R_n crossing-tail minima (draft, 2026-12-14)

Source: Gemini blueprint `_Inbox/gemini/logic-unity/processed/2026-12-14-rn-crossing-tail-minima-blueprint.md`.
Lean: `lean/LogicUnity/CrossRepo/RnCrossingTailMinima.lean`, `RnCrossingTailExamples.lean`
(new files, not imported in `LogicUnity.lean`, uncommitted).

## Overlap notice

Astra had already proved this theorem before this draft was finished:
`RnLimitRowMinima.lean` (commit `a3a3d78`) has the same `CrossingTailTop`
class (structure form: `SecondTargetsTop` and `i < j → d < j → rel 1 i j → i ≤ d`;
this is equivalent to `TailFree` here), the truncation lemma, the anchored and plain
least-cover theorems and the tail formula. `RnRootedMinima.lean` (`ef3267b`) puts
crossing-tail blocks into the `Rooted` grammar, which is closed under serial sums
**and** common row-one roots. `RnLimitRowCode.lean` proves the sibling family
`diagram k` coverable in pure R₂ without conditions and transports it to original codes.
The development here was written independently. It is a cross-check, not the
primary record.

## Gemini's steps: checked

All of the blueprint's steps are correct as stated. Lemma 1 is truncation by right convexity of
row one. Theorem 2 uses the limit target (`strict_higher_row_target_isLimit`), so the
truncated cover lies below `f d` and reflects below `f i` (`coverAbove_reflect_below`
with k = 2). Then come the tail formula and serial closure. The A-R1030 error does not recur.
One small point: the case of a reflexive row-one edge in the tail needs
`first_of_second ∘ second_refl_of_presents`.

## PROVED (Lean, axioms propext / Classical.choice / Quot.sound)

- `covAbove_truncateTail`, `cov_truncateTail` (Lemma 1).
- `minimumAbove_cov_of_crossingTailTop`, `isLeastAbove_…`, `minimumMap_cov_…`,
  `isLeast_…` and `unique_of_crossingTailTop` (Theorem 2(1)).
- `minimumAbove_tail_eq` and `minimumMap_tail_eq`: μ(x) = μ(d) + (x − d) (Theorem 2(2)).
- `SerialCrossing`, `serialCrossing_minimumMap_isLeast`,
  `serialCrossing_minimumMap_sum` (the joinMap constructor formula) and `Serial.toCrossing`.
  `crossingTailTop_appendIsolated` shows that free tails stay in the class.
- Examples, each conditional on coverability: `pepN3pow n` (p_ep·N(3)^n) has a least cover with
  children at μ(b)+r. `RnTopPoint.A1` has a least cover with least top μ(b)+1 (no `PairsBelow`/`PairsFrom`;
  those are needed only for the numerical value μ(b)). `A_c` has a least cover, μ(t)=μ(b)+1 and
  μ(c) ≤₁ μ(b)+1. `c <₂ b <₁ t` has μ(t)=μ(b)+1. A three-block serial example is also included.
- `A2_not_crossingTailTop`: A2 has no crossing-tail pivot.

## Boundary

Gemini named A2 (`0 <₁ 1..4`, `1 <₂ 2`, `3 <₂ 4`) as the next boundary. That is now
obsolete: A2 has the shape root(pair ⊕ pair), which Astra's `Rooted.root`/`sum`
constructors cover (CONJECTURE: definitional match not checked in Lean here).
The memo's claim `g 4 ≥ g 2 + ε₀·(ω+1)` was not checked.
