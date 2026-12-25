import LogicUnity.CrossRepo.DotWalls3TransfiniteMissingIndex

/-! Identify the index of the first third-row target in the actual
hard-wall enumeration of ANY larger interval, without assuming
the global hard-wall converse. Combined with the missing-index
epsilon theorem, a least missing wall must have epsilon index
strictly beyond the entire order-two answer. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents)
open LogicUnity.CrossRepo.R3CoreAgreement
open Alexander313.Carlson (coreBound)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

theorem interval_embedding_le {A B:O} (f:Set.Iio A→Set.Iio B) (mono:StrictMono f):A≤B := by
  have le:∀ a:O,(ha:a < A)→a≤(f ⟨a,ha⟩).1 := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro ha
      exact le_of_forall_lt fun b hb=>(ih b hb (hb.trans ha)).trans_lt (mono (Subtype.mk_lt_mk.2 hb))
  exact le_of_forall_lt fun a ha=>(le a ha).trans_lt (f ⟨a,ha⟩).2

theorem wall_below_first_target_iff {R:Rows} (hR:presents (· ≤ 3) false R)
    {T a H:O} (first:RowTargetsAbove R 3 T) (at':a < T) (edge:R 3 a T)
    (ht:H < T) : HardWall R H↔H∈canonicalRange 2 := by
  constructor
  · intro hw
    have hcb:H < coreBound:=by
      by_contra! ge
      have reach:R 1 coreBound T:=
        (first_third_root_eq_coreBound hR first at' edge).1 ▸ root_mem (rowOneLaws_N hR (by decide)) T
      exact hw coreBound ge T ht reach
    have hw2:HardWall S2 H:=(hardWall_iff_in_R3_below_coreBound hR hcb).1 hw
    exact (mem_canonicalRangeN_iff (by decide:1≤2) S2_presents hardWallConverseN_two).2
      ⟨by rwa [coreBoundN_two_eq_coreBound],hw2⟩
  · intro mem
    exact canonical_hardWall_N (by decide:1≤3) hR
      ⟨H,canonicalRange_subset_of_le (by decide:1≤2) (by decide:2≤3) mem⟩

theorem first_target_index {R:Rows} (hR:presents (· ≤ 3) false R)
    {T a B:O} (first:RowTargetsAbove R 3 T) (at':a < T) (edge:R 3 a T) (tb:T < B):
    canonicalAnswer 2 < thetaB R B ∧ lhB R B (canonicalAnswer 2)=T := by
  let C:=canonicalAnswer 2
  have Tpos:T∈PosMinSet R 3:=first_row3_target_mem_posMinSet hR at' edge first
  have hw:HardWall R T:=signedMinSet_subset_hardWall hR (by decide) (posMinSet_subset_signedMinSet R 3 Tpos)
  let e:=wallsBelowIso R B
  let ti:O:=(e ⟨T,tb,hw⟩).1
  have tiB:ti < thetaB R B:=(e ⟨T,tb,hw⟩).2
  have e_eq:e ⟨T,tb,hw⟩=(⟨ti,tiB⟩:Set.Iio (thetaB R B)):=rfl
  have hti:lhB R B ti=T:=by
    simp only [lhB,dif_pos tiB]
    change (e.symm ⟨ti,tiB⟩).1=T
    rw [←e_eq,e.symm_apply_apply]
  have from2:∀ i:Set.Iio C,lhValN 2 i.1 < T:=fun i=>
    (lhValN_two_lt i.2).trans ((coreBound_lt_third_source hR at' edge).trans at')
  have mem2:∀ i:Set.Iio C,lhValN 2 i.1∈WallsBelow R B:=fun i=>
    ⟨(from2 i).trans tb,(wall_below_first_target_iff hR first at' edge (from2 i)).2 (lhValN_mem i.2)⟩
  let f:Set.Iio C→Set.Iio ti:=fun i=>⟨(e ⟨lhValN 2 i.1,mem2 i⟩).1,
    e.strictMono (show (⟨lhValN 2 i.1,mem2 i⟩:WallsBelow R B)<⟨T,tb,hw⟩ from from2 i)⟩
  have fm:StrictMono f:=fun i j ij=>e.strictMono
    (show (⟨lhValN 2 i.1,mem2 i⟩:WallsBelow R B)<⟨lhValN 2 j.1,mem2 j⟩ from lhValN_strictMono ij j.2)
  have to2:∀ i:Set.Iio ti,lhB R B i.1∈canonicalRange 2:=by
    intro i
    have ht:lhB R B i.1 < T:=hti ▸ lhB_strictMono i.2 tiB
    exact (wall_below_first_target_iff hR first at' edge ht).1 (lhB_wall (i.2.trans tiB))
  let g:Set.Iio ti→Set.Iio C:=fun i=>canonicalAnswer_iso 2 ⟨lhB R B i.1,to2 i⟩
  have gm:StrictMono g:=fun i j ij=>(canonicalAnswer_iso 2).strictMono
    (show (⟨lhB R B i.1,to2 i⟩:canonicalRange 2)<⟨lhB R B j.1,to2 j⟩ from lhB_strictMono ij (j.2.trans tiB))
  have eq:C=ti:=le_antisymm (interval_embedding_le f fm) (interval_embedding_le g gm)
  change canonicalAnswer 2=ti at eq
  exact ⟨by rwa [eq],by rwa [eq]⟩

theorem least_missing_R3_index_strictly_above_R2 {T a H₀:O}
    (first:RowTargetsAbove (canon (· ≤ 3) false) 3 T) (at':a < T)
    (edge:canon (· ≤ 3) false 3 a T) (hB:H₀<coreBoundN 3)
    (hmin:IsLeastNonPosWall (canon (· ≤ 3) false) 3 H₀) :
    ∃ lam < thetaB (canon (· ≤ 3) false) (coreBoundN 3),
      lhB (canon (· ≤ 3) false) (coreBoundN 3) lam=H₀ ∧
      canonicalAnswer 2 < lam ∧ ω^lam=lam := by
  let R:=canon (· ≤ 3) false
  let B:=coreBoundN 3
  have hR:presents (· ≤ 3) false R:=presents_canon _ _
  have rt:=walls3_counterexample_root_gt_R2_exponential hR first at' edge hmin
  have big:coreBound < T:=(coreBound_lt_third_source hR at' edge).trans at'
  have Tlt:T < H₀:=by
    have tQ:T≤T*ω^canonicalAnswer 2+T+T:=le_add_self.trans le_self_add
    exact (tQ.trans_lt rt).trans_le (LogicUnity.CrossRepo.RnKappaIndex.root_le (rowOneLaws_N hR (by decide)) H₀)
  obtain ⟨CB,Ceq⟩:=first_target_index hR first at' edge (Tlt.trans hB)
  obtain ⟨lam,lamB,lamEq,eps⟩:=least_missing_wall_index_epsilon (by decide:2≤3) hB hmin
  have cl:canonicalAnswer 2 < lam:=by
    by_contra! no
    rcases no.lt_or_eq with h|h
    · exact Tlt.not_ge (Ceq ▸ (lamEq ▸ (lhB_strictMono h CB).le))
    · exact Tlt.ne (by rw [←Ceq,←lamEq,h])
  exact ⟨lam,lamB,lamEq,cl,eps⟩

#print axioms first_target_index
#print axioms least_missing_R3_index_strictly_above_R2
end LogicUnity.CrossRepo.DotWalls3Transfinite
