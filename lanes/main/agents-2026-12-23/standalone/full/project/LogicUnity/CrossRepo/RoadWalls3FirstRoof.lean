-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadWalls3FirstRoof; 23 of 240 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import Mathlib.SetTheory.Ordinal.CantorNormalForm
import LogicUnity.CrossRepo.RnPatternWQODichotomy

/-! # RoadWalls3FirstRoof

7 of the 21 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadWalls3FirstRoof:
`nestRel`, `nest`, `nest_size`, `nest_rel`, `nest_pattern`.
-/

namespace LogicUnity.CrossRepo.RoadWalls3FirstRoof

open Ordinal OriginalProblems.Patterns Proofs.N61

open scoped Ordinal

variable {R : Rows}

/-- Four points 0 < 1 < 2 < 3 with 0 ≤₂ 3 and 1 ≤₃ 2 (and what follows from this). -/
def nestRel (k i j : ℕ) : Bool :=
  decide (i ≤ j) && (decide (k = 0) || decide (i = j) || (decide (i = 0) && (decide (k = 1) || (decide (k = 2) && decide (j = 3))))
    || (decide (i = 1) && decide (j = 2)))

def nest : ℕ := RnPatternWQODichotomy.encodePattern 3 4 nestRel

theorem nest_size : size nest = 4 := RnPatternWQODichotomy.encodePattern_size _ _ _

theorem nest_rel {k i j : ℕ} (a : k ≤ 3) (p : i < 4) (q : j < 4) : rel nest k i j ↔ nestRel k i j = true := by
  cases k with
  | zero => simp [nestRel, rel]
  | succ k => simp [nest, RnPatternWQODichotomy.encodePattern_rel (Nat.succ_pos _) a p q]

theorem bool_law : ∀ a b c d e f : Bool, (a && (!b || c) && (!b || !d || e) && (!c || !f || !e || b)) = true →
    a = true ∧ (b = true → c = true) ∧ (b = true → d = true → e = true) ∧ (c = true → f = true → e = true → b = true) := by
  decide

theorem nest_check : ∀ (k : Fin 3) (i j l : Fin 4), (nestRel (k+1) i i && (!nestRel (k+1) i j || nestRel k i j) &&
    (!nestRel (k+1) i j || !nestRel (k+1) j l || nestRel (k+1) i l) &&
    (!nestRel k i j || !nestRel k j l || !nestRel (k+1) i l || nestRel (k+1) i j)) = true := by decide

theorem nest_pattern : pattern 3 nest := by
  refine ⟨by rw [nest_size]; decide, ?_⟩
  intro k a x i y j z l
  rw [nest_size] at i j l
  simp only [nest_rel a i i, nest_rel a i j, nest_rel a j l, nest_rel a i l,
    nest_rel (le_of_lt a) i j, nest_rel (le_of_lt a) j l]
  exact bool_law _ _ _ _ _ _ (nest_check ⟨k, a⟩ ⟨x, i⟩ ⟨y, j⟩ ⟨z, l⟩)

end LogicUnity.CrossRepo.RoadWalls3FirstRoof
