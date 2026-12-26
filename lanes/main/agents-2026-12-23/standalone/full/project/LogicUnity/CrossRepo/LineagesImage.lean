-- Origin: logic-unity, module LogicUnity.CrossRepo.LineagesImage; 17 of 104 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import Mathlib.SetTheory.Ordinal.CantorNormalForm
import LogicUnity.CrossRepo.RnPatternWQODichotomy

/-! # LineagesImage

4 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Lineages:
`tripleCode`, `triple_size`, `triple_rel`, `triple_pattern`.
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N61

open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}

variable {n k : ℕ}

variable {r m : ℕ}

/-- A three-element full third-row chain cannot occur below the first restart limit. -/
def tripleCode := RnPatternWQODichotomy.encodePattern 3 3 (fun _ i j => decide (i ≤ j))

theorem triple_size : size tripleCode = 3 :=
  RnPatternWQODichotomy.encodePattern_size _ _ _

theorem triple_rel {k i j : ℕ} (a : k ≤ 3) (p : i < 3) (q : j < 3) :
    rel tripleCode k i j ↔ i ≤ j := by
  cases k with
  | zero => rfl
  | succ k =>
    simp [tripleCode,RnPatternWQODichotomy.encodePattern_rel (Nat.succ_pos _) a p q]

theorem triple_pattern : pattern 3 tripleCode := by
  refine ⟨by rw [triple_size]; decide,?_⟩
  intro k a x i y j z l
  rw [triple_size] at i j l
  simp only [triple_rel a i i,triple_rel a i j,triple_rel a j l,triple_rel a i l,
    triple_rel (le_of_lt a) i j,triple_rel (le_of_lt a) j l]
  exact ⟨le_rfl,id,fun p q => p.trans q,fun p _ _ => p⟩

end

end LogicUnity.CrossRepo.Lineages
