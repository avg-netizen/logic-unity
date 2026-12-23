import LogicUnity.CrossRepo.RoadCrossRootWqoFine
import LogicUnity.CrossRepo.RoadCrossRootWqoReadEx

/-!
# CROSS-ROOT: normal forms of small tapes, checked by the kernel
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
/-- The number of steps, and of factors, on the top level; and the rows of the bottom. -/
def Fms.len : Fms → ℕ
  | .nil => 0
  | .eps t => t.len+1
  | .ins _ _ _ t => t.len+1
  | .lt _ t => t.len+1
def Fm.top : Fm → Option (ℕ × ℕ × ℕ)
  | .row B _ ps ls => some (B.rows.length,ps.len,ls.len)
  | _ => none

/-- Three closed rows over the seed: one bottom of five rows, three steps, three closings. -/
theorem top_three : (nfT rowThree.rows).top = some (5,3,3) := by decide +kernel
/-- A letter is opened: its form is that of the letter as a tape of its own. -/
theorem top_letter : (nfT rowLet.rows).top = some (5,3,4) ∧ fac rowOne.rows = [rowOne.rows] := by decide +kernel
/-- The literal leaf of `twin_leaf` is opened; its tree with a row has the same form. -/
theorem top_leaf : (nfT lowT.rows).top = some (1,2,1) ∧ lowT.nf = (Tr.leaf lowT.rows 3).nf := by
  refine ⟨by decide +kernel,?_⟩
  obtain ⟨e,a,b⟩ := twin_leaf
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp a
  obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp b
  exact (Tr.nf_iff hD hE).mpr e
theorem work_three : work rowThree.rows = 415 ∧ rowThree.rows.length = 74 := by decide +kernel

/-- **`covF` is strictly finer than `covT`.** -/
theorem covF_strict : covT mixT.rows rowThree.rows = true ∧ covF mixT.rows rowThree.rows = false := by
  have a : cov mixT.rows rowThree.rows = true := cov_value (by decide +kernel)
  have b : rowsLe mixT.rows rowThree.rows = true := by unfold rowsLe; rw [subL_eq]; decide +kernel
  have c : formLe mixT.rows rowThree.rows = false := by decide +kernel
  exact ⟨covT_iff.mpr ⟨a,b⟩,by rw [covF,c,Bool.and_false]⟩
/-- A pair that `covF` keeps. -/
theorem covF_keeps : covF rowOne.rows rowPos.rows = true := by
  have a : cov rowOne.rows rowPos.rows = true := cov_value (by decide +kernel)
  have b : rowsLe rowOne.rows rowPos.rows = true := by unfold rowsLe; rw [subL_eq]; decide +kernel
  have c : formLe rowOne.rows rowPos.rows = true := by decide +kernel
  exact covF_iff.mpr ⟨covT_iff.mpr ⟨a,b⟩,c⟩

/-- A closed word of two steps in one closed row. -/
def capT : Tr := .row .cls sd ins1 (.cap ins1 (.cat aW aW))
/-- **The embedding of normal forms alone is not monotone for the ranks**, even with the rows. So `cov` is needed in `covF`. -/
theorem form_not_ranks : formLe capT.rows rowThree.rows = true ∧ rowsLe capT.rows rowThree.rows = true ∧
    (capT.desc.bind fun D => rowThree.desc.map fun E => cmpG D E) = some .gt :=
  ⟨by decide +kernel,by unfold rowsLe; rw [subL_eq]; decide +kernel,by decide +kernel⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
