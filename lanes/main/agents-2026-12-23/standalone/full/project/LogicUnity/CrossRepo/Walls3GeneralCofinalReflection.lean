-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3GeneralCofinalReflection; 21 of 474 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination
import LogicUnity.CrossRepo.Walls3MinCardAnatomy

/-! # Walls3GeneralCofinalReflection

3 of the 36 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3GeneralCofinalReflection:
`rowOne_of_cofinal_rowOne`, `rowTwo_of_cofinal_rowTwo_N`.
-/

namespace LogicUnity.CrossRepo.Walls3GeneralCofinalReflection

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode

open Walls3GlobalBoundBarrier Walls3MinCardAnatomy

open Walls3Complete3pt4ptElimination

open LogicUnity.CrossRepo.R3FirstLaws (row_succ_respects third_target_rowOne_cofinal)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh)

open scoped Ordinal

private abbrev O := Ordinal.{0}

section CofinalClosure

/-- Right-closure of `rows 1` under strictly cofinal `rows 1`-targets (`1 ≤ n`). -/
theorem rowOne_of_cofinal_rowOne {rows : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {x c : O} (hxc : x < c)
    (hcof : ∀ y < c, ∃ z, y < z ∧ z < c ∧ rows 1 x z) :
    rows 1 x c := by
  refine Proofs.N61.rowOne_right_at_limit hR hn hxc ?_ ?_
  · intro p hp
    obtain ⟨z, hpz, hzc, _⟩ := hcof p hp
    exact ⟨z, hzc, hpz⟩
  · intro d hd hdc
    obtain ⟨z, hdz, _, h1xz⟩ := hcof d hdc
    exact Proofs.N61.rowOne_between hR hn hd hdz.le h1xz

/-- Right-closure of `rows 2` under strictly cofinal `rows 2`-targets (`2 ≤ n`). -/
theorem rowTwo_of_cofinal_rowTwo_N {rows : Rows} {n : ℕ}
    (hR : presents (· ≤ n) false rows) (h2n : 2 ≤ n)
    {x c : O} (hxc : x < c)
    (hcof : ∀ y < c, ∃ z, y < z ∧ z < c ∧ rows 2 x z) :
    rows 2 x c :=
  Walls3Complete3pt4ptElimination.rowTwo_of_cofinal_rowTwo hR h2n hxc hcof

end CofinalClosure

end LogicUnity.CrossRepo.Walls3GeneralCofinalReflection
