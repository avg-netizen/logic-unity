-- Origin: logic-unity, module LogicUnity.CrossRepo.RnSerialCalibrationShift; 9 of 862 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.RnFirstPairWitness

/-! (Text of the whole file in the library; not everything it names is kept here.)

# The hard-wall shift isomorphism for pure R₂

Setting: `presents (· ≤ 2) false rows`. An ordinal `H` is a *hard wall* when no
point at or below `H` reaches any point above `H` in row one.

**Theorem (`shift_iff`).** If `H` is a hard wall then, for every `a ≤ β`,

  `rows k (H + a) (H + β) ↔ rows k a β`   for `k = 1, 2`.

So `z ↦ H + z` is an exact `{≤, rows 1, rows 2}` isomorphism of the whole
ordinal line onto the part at or above `H`.

Proof: transfinite induction on `β`. Both directions reduce a formula over one
side to a formula over the other side with the same quantifier prefix. The
reduction is semantic. A **type-definability lemma** (`definable`) states that
every predicate of an `N`-tuple that is invariant under the atomic
`{≤, rows 1, rows 2}`-type of the tuple, on any domain, is defined there by a
single matrix (a finite disjunction of complete atomic diagrams). With it:

* `lift2` (offsets to shifted points): low witnesses (at most `H`) are frozen,
  low universal witnesses are absorbed into the defined predicate, and only
  offsets above `H` are quantified, over `[0, γ)`.
* `lower2` (shifted points to offsets): the formula is relativized to `≥ H`
  with `H` as an extra parameter.

The atom bookkeeping across the wall is `sameType_shift` / `sameType_unshift`.
This formalizes Theorem 1 of the Gemini memo
`2026-12-14-rn-hard-wall-shift-and-an-family-blueprint.md`, checked by hand in
A-R1033; the Σ₂ CNF split of the memo is replaced by type-definability.
-/

namespace LogicUnity.CrossRepo.RnSerialCalibration

open Classical Ordinal OriginalProblems.Patterns

open scoped Ordinal

abbrev Mx := OriginalProblems.Patterns.Matrix

/-! ### 2. Hard walls and atoms across a wall -/

section Shift

variable {rows : Rows}

/-- No point at or below `H` reaches beyond `H` in row one. -/
def HardWall (rows : Rows) (H : Ord) : Prop := ∀ u ≤ H, ∀ y, H < y → ¬ rows 1 u y

end Shift

/-! ### 3. Quantifier prefixes -/

section Prefix

variable {rows : Rows}

open RnFirstPairWitness (push)

theorem push_lt {k : ℕ} (x : Fin k → Ord) (v : ℕ → Ord) {i : ℕ} (h : i < k) :
    push k x v i = x ⟨i, h⟩ := by
  simp [push, h]

theorem push_ge {k : ℕ} (x : Fin k → Ord) (v : ℕ → Ord) {i : ℕ} (h : k ≤ i) :
    push k x v i = v (i - k) := by
  simp [push, show ¬ i < k by omega]

end Prefix

end LogicUnity.CrossRepo.RnSerialCalibration
