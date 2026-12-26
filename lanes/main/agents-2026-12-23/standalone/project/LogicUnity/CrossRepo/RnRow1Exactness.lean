-- Origin: logic-unity, module LogicUnity.CrossRepo.RnRow1Exactness; 7 of 439 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Universal row-one horizon tightness at coordinate-minimal covers

Blueprint: `_Inbox/gemini/logic-unity/processed/2026-12-14-rn-universal-row1-exactness-and-horizon.md` §1.
Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-ROW1-EXACTNESS-draft.md`.

Setting: any `presents allowed additive rows` with every row `1 ≤ k ≤ n` allowed (pure or
additive, any `n ≥ 1`), any valid code `pattern n c`, any positive cover `μ`.

* `segment_reflect` (general law): if `μ i ≤₁ b` and the segment `μ[i..r]` lies below `b`,
  the whole segment can be moved below `μ i`, keeping every point outside `[i, r]` fixed
  and every order/row atom (rows `≤ n`) among the points `≤ r` unchanged.
* `no_escape` (Lemma 1): no required edge of rows `1..n` leaves `[i, r(i)]`.
* `not_rows1_succ_of_min` (Theorem 1): if `μ` is coordinate-minimal at `i`, then
  `¬ rows 1 (μ i) (μ (r i) + 1)`, where `r i` is the rightmost row-one target of `i`.
* `rows1_iff_le_of_min`, `hor_eq_of_min`: the row-one horizon of `μ i` is exactly
  `μ (r i) + 1` (in the sense of `RnExactHorizon.hor`).
* `no_accidental_of_min` (Corollary 2): no accidental row-`k` edge (`1 ≤ k ≤ n`) from `μ i`.
* `row1_exact_of_isLeast`: a pointwise least positive cover is row-one exact, for every `n`.
* `exact_of_isLeast_one` (n = 1): a pointwise least positive cover is an exact signed
  realization, pure or additive.
* `not_exact_iff_of_isLeast_two` (n = 2): exactness fails iff some required row-one edge
  that is not required row-two is accidentally row two.
-/

namespace LogicUnity.CrossRepo.RnRow1Exactness

open OriginalProblems.Patterns Ordinal

/-- Extend a finite labelling by zero. -/
noncomputable def ext {m : ℕ} (μ : Fin m → Ord) (t : ℕ) : Ord :=
  if h : t < m then μ ⟨t, h⟩ else 0

theorem ext_val {m : ℕ} (μ : Fin m → Ord) (x : Fin m) : ext μ x.val = μ x := by
  simp [ext, x.isLt]

/-! ### 2. Pattern combinatorics (Lemma 1) -/

theorem rel_zero_iff (c x y : ℕ) : rel c 0 x y ↔ x ≤ y := by
  simp [rel]

end LogicUnity.CrossRepo.RnRow1Exactness
