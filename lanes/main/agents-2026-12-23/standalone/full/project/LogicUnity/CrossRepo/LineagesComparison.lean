-- Origin: logic-unity, module LogicUnity.CrossRepo.LineagesComparison; 7 of 104 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.HeightWilkenTraceHeight
import LogicUnity.CrossRepo.LineagesBaseCore
import Proofs.N61.CoreBridge

/-! # LineagesComparison

2 of the 13 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Lineages:
`two_type`.
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open Alexander313.Carlson (coreBound)

open RnSerialCalibration (rows_le rows_refl hardWall_zero)

open RnAnFamily (rows1_between)

open RnBeyondCore RnBeyondCoreOmegaPowOmega

open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}

variable {n k : ℕ}

open RnII3Canonical313 RnGeneralCoreHierarchy HeightWilkenTrace

theorem two_signed_exact :
    coreDescription 2 false (sourceCore 2 false) (Set.Iio DotBuchholzReference.O)
      DotBuchholzReference.O := by
  rw [← C_eq_O]
  exact ⟨Q,hQ,signed_two,⟨OrderIso.refl _⟩⟩

theorem two_type : canonicalCoreType 2 false = DotBuchholzReference.O :=
  ((coreDescription_source_iff _ _ _ _).mp two_signed_exact).2.symm

end

end LogicUnity.CrossRepo.Lineages
