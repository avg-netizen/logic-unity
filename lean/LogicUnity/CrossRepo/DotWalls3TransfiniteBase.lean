import LogicUnity.CrossRepo.DotWalls3TransfiniteCompare
import R1Calculator.Correctness

/-! The base of the new comparison tree consists of pure R2 plus
the unique first third-row edge. Also an unconditional local
HardWallConverse through the entire transfinite boundary. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem root_le)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove lower_two_agreement_of_rowTargets)
open LogicUnity.CrossRepo.R3CoreAgreement
open LogicUnity.CrossRepo.R3FirstBound (S2)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega
open scoped Ordinal

theorem first_row3_base_iff {R:Rows} (hR:presents (· ≤ 3) false R)
    {T a u w:O} (first:RowTargetsAbove R 3 T) (at':a < T) (edge:R 3 a T)
    (uw:u < w) (wt:w≤T):
    R 3 u w ↔ u=a∧w=T := by
  constructor
  · intro e
    have eq:w=T:=le_antisymm wt (first u w uw e)
    subst w
    refine ⟨?_,rfl⟩
    rcases lt_trichotomy u a with ua|ua|au
    · have r:=RnRowKComponents.rowK_preds_related hR (k:=3) (by decide)
        (fun j _ hj=>hj) ua.le e edge
      exact absurd (first u a ua r) at'.not_ge
    · exact ua
    · have r:=RnRowKComponents.rowK_preds_related hR (k:=3) (by decide)
        (fun j _ hj=>hj) au.le edge e
      exact absurd (first a u au r) uw.not_ge
  · rintro ⟨rfl,rfl⟩
    exact edge

def RowAnswer.baseHolds (a T:O) (k:ℕ):RowAnswer→Prop
  | .none=>False
  | .one=>k=1
  | .base u w=>if k≤2 then S2 k u w else u=a∧w=T

theorem R3_compare_by_R2_first_edge {R:Rows}
    (hR:presents (· ≤ 3) false R) {T a x y:O}
    (first:RowTargetsAbove R 3 T) (at':a < T) (edge:R 3 a T)
    (xy:x < y) (yb:y≤T*ω^(canonicalAnswer 2)+T+T):
    ∃ v,TowerRead T x y v ∧
      (∀ k,1≤k→k≤3→(R k x y↔v.baseHolds a T k)) := by
  obtain ⟨v,tr,sound,bound⟩:=R3_compare_through_R2_exponential hR first at' edge xy yb
  refine ⟨v,tr,fun k hk1 hk3=> (sound k hk1 hk3).trans ?_⟩
  cases v with
  | none=>rfl
  | one=>rfl
  | base u w=>
    obtain ⟨uw,wt⟩:=bound u w rfl
    change R k u w ↔ if k≤2 then S2 k u w else u=a∧w=T
    split
    · exact lower_two_agreement_of_rowTargets hR first w wt k (by assumption) u
    · have eq:k=3:=by omega
      subst k
      exact first_row3_base_iff hR first at' edge uw wt

theorem local_hardWallConverse_R2_exponential {R:Rows} (hR:presents (· ≤ 3) false R)
    {T a y:O} (first:RowTargetsAbove R 3 T) (at':a < T) (edge:R 3 a T)
    (yb:y≤T*ω^(canonicalAnswer 2)+T+T) (hw:HardWall R y):
    y∈PosMinSet R 3 := by
  by_contra non
  let A:Set O:={H | HardWall R H∧H∉PosMinSet R 3}
  have hne:A.Nonempty:=⟨y,hw,non⟩
  let H₀:=sInf A
  have mem:H₀∈A:=csInf_mem hne
  have hleast:IsLeastNonPosWall R 3 H₀:=by
    refine ⟨mem.1,mem.2,fun H lt hW=>?_⟩
    by_contra hn
    exact lt.not_ge (csInf_le (OrderBot.bddBelow A) (show H∈A from ⟨hW,hn⟩))
  have le_y:H₀≤y:=csInf_le (OrderBot.bddBelow A) (show y∈A from ⟨hw,non⟩)
  have root_le':root (R 1) H₀≤H₀:=root_le (rowOneLaws_N hR (by decide)) H₀
  exact (walls3_counterexample_root_gt_R2_exponential hR first at' edge hleast).not_ge
    (root_le'.trans (le_y.trans yb))

/-! Existing sub-epsilon numerical boundary checks, included
explicitly to verify the hard cuts in the base control. -/
open R1Calculator
private def oneO:NONote:=⟨ONote.oadd ONote.zero 1 ONote.zero,by decide⟩
private def twoO:NONote:=⟨ONote.oadd ONote.zero 2 ONote.zero,by decide⟩
private def om:NONote:=⟨ONote.oadd oneO.val 1 ONote.zero,by decide⟩
private def om1:NONote:=⟨ONote.oadd oneO.val 1 oneO.val,by decide⟩
private def om2:NONote:=⟨ONote.oadd oneO.val 1 twoO.val,by decide⟩
private def omSq:NONote:=⟨ONote.oadd twoO.val 1 ONote.zero,by decide⟩
private def omSq1:NONote:=⟨ONote.oadd twoO.val 1 oneO.val,by decide⟩
private def omSq2:NONote:=⟨ONote.oadd twoO.val 1 twoO.val,by decide⟩
theorem base_calculator_checks:
    endpoint om.val=om1.val ∧ intervalCheck om om1=true ∧ intervalCheck om om2=false ∧
    endpoint omSq.val=omSq2.val ∧ intervalCheck omSq omSq2=true ∧
    intervalCheck omSq1 omSq2=false := by decide

#print axioms R3_compare_by_R2_first_edge
#print axioms local_hardWallConverse_R2_exponential
#print axioms base_calculator_checks
end LogicUnity.CrossRepo.DotWalls3Transfinite
