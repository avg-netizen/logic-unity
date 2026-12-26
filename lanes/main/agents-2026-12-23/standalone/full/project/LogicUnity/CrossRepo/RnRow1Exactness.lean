-- Origin: logic-unity, module LogicUnity.CrossRepo.RnRow1Exactness; 18 of 439 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! # RnRow1Exactness

5 of the 23 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnRow1Exactness:
`ext`, `ext_val`, `rel_zero_iff`, `rel_le`.
-/

namespace LogicUnity.CrossRepo.RnRow1Exactness

open OriginalProblems.Patterns Ordinal

/-- Extend a finite labelling by zero. -/
noncomputable def ext {m : ℕ} (μ : Fin m → Ord) (t : ℕ) : Ord :=
  if h : t < m then μ ⟨t, h⟩ else 0

theorem ext_val {m : ℕ} (μ : Fin m → Ord) (x : Fin m) : ext μ x.val = μ x := by
  simp [ext, x.isLt]

theorem rel_zero_iff (c x y : ℕ) : rel c 0 x y ↔ x ≤ y := by
  simp [rel]

theorem rel_one_of_rel {n c : ℕ} (hc : pattern n c) {x y : ℕ} (hx : x < size c)
    (hy : y < size c) : ∀ {k : ℕ}, 1 ≤ k → k ≤ n → rel c k x y → rel c 1 x y
  | 0, h1, _, _ => absurd h1 (by omega)
  | 1, _, _, h => h
  | j + 2, _, hkn, h =>
      rel_one_of_rel hc hx hy (by omega) (by omega)
        ((hc.2 (j + 1) (by omega) x hx y hy y hy).2.1 h)

theorem rel_le {n c : ℕ} (hc : pattern n c) (hn : 1 ≤ n) {k x y : ℕ} (hx : x < size c)
    (hy : y < size c) (hk : 1 ≤ k) (hkn : k ≤ n) (h : rel c k x y) : x ≤ y :=
  (rel_zero_iff c x y).1
    ((hc.2 0 (by omega) x hx y hy y hy).2.1 (rel_one_of_rel hc hx hy hk hkn h))

end LogicUnity.CrossRepo.RnRow1Exactness
