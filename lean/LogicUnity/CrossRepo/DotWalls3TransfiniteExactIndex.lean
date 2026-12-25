import LogicUnity.CrossRepo.DotWalls3TransfiniteIndexTransfer

/-! Compute the actual hard-wall index of every stage up to and
including the earlier R2 answer. In particular the positive boundary
is at index C·ω^C, not merely at some unspecified large index. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open RnCarlsonRecurrence (AddIndecomp)
open Alexander313.Carlson (coreBound)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

theorem towerWall_lt_coreBound {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z a:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (ac:a≤canonicalAnswer 2):towerWall T a < coreBoundN 3:=by
  have p:=towerWall_positive hR first zt edge ac
  rw [posMinSet_eq_canonicalRange (by decide:1≤3) hR] at p
  obtain ⟨c,hc,eq⟩:=p
  rw [←eq]
  exact canonicalValue_lt_coreBoundN hc

theorem towerWall_at_actual_index {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T) :
    ∀ a≤canonicalAnswer 2,
      towerM (canonicalAnswer 2) a < thetaB R (coreBoundN 3) ∧
      lhB R (coreBoundN 3) (towerM (canonicalAnswer 2) a)=towerWall T a := by
  let C:=canonicalAnswer 2
  let B:=coreBoundN 3
  have Cp:0 < C:=zero_lt_canonicalAnswerN (by decide)
  have big:coreBound < T:=(coreBound_lt_third_source hR zt edge).trans zt
  have tp:0 < T:=zero_le.trans_lt big
  have bInd:AddIndecomp B:=coreBoundN_add_indecomp (by decide:1≤3)
  intro a
  induction a using Ordinal.limitRecOn with
  | zero=>
    intro ac
    have tb:T < B:=by simpa [towerWall] using towerWall_lt_coreBound hR first zt edge (zero_le:0≤C)
    simpa [towerM,towerWall] using first_target_index hR first zt edge tb
  | add_one a ih=>
    intro ac
    have al:a < C:=(lt_add_one a).trans_le ac
    have ap:0 < a+1:=zero_le.trans_lt (lt_add_one a)
    obtain ⟨idx,eq⟩:=ih al.le
    have S:=towerWallStage hR first zt edge ap ac
    have WB:(towerM T (a+1))+towerOffset T (a+1) < B:=by
      rw [←towerWall_eq ap]
      exact towerWall_lt_coreBound hR first zt edge ac
    have Wp:0 < towerWall T a:=
      (mul_pos tp (Ordinal.opow_pos _ Ordinal.omega0_pos)).trans_le (towerM_le_wall T a)
    rw [←towerWall_mul_omega tp big al] at S WB
    have step:=stage_index_succ hR (by decide) bInd idx eq Wp S WB
    rw [show towerM C a*ω=towerM C (a+1) by unfold towerM;rw [mul_assoc,←Ordinal.opow_succ,Order.succ_eq_add_one],
      towerWall_mul_omega tp big al,←towerWall_eq ap] at step
    exact step
  | limit a lim ih=>
    intro ac
    haveI:Small.{0} (Set.Iio a):=small_Iio _
    have S:=towerWallStage hR first zt edge lim.bot_lt ac
    have WB:towerM T a+towerOffset T a < B:=by
      rw [←towerWall_eq lim.bot_lt]
      exact towerWall_lt_coreBound hR first zt edge ac
    have Jlim:Order.IsSuccLimit (towerM C a):=
      Ordinal.isSuccLimit_mul_right Cp (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 lim.bot_lt.ne')
    have hF:∀ i:Set.Iio a,towerM C i.1 < thetaB R B:=fun i=>
      (ih i.1 i.2 (i.2.le.trans ac)).1
    have hW:∀ i:Set.Iio a,towerWall T i.1 < towerM T a:=by
      intro ⟨i,il⟩
      rcases eq_zero_or_pos i with rfl|ip
      · simpa [towerM,towerWall] using towerM_mono tp lim.bot_lt
      · have ic:i < C:=il.trans_le ac
        rw [towerWall_eq ip,towerOffset,if_neg ic.ne]
        exact (towerW_lt_next tp big ip ic).trans
          (towerM_mono tp (by simpa [Order.succ_eq_add_one] using lim.succ_lt il))
    have cof:(⨆ i:Set.Iio a,lhB R B (towerM C i.1))=towerM T a:=by
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro i
        rw [(ih i.1 i.2 (i.2.le.trans ac)).2]
        exact (hW i).le
      · rw [←towerM_limit tp lim]
        apply Ordinal.iSup_le
        intro i
        exact (towerM_le_wall T i.1).trans
          (by rw [←(ih i.1 i.2 (i.2.le.trans ac)).2]; exact Ordinal.le_iSup _ i)
    have res:=stage_index_cofinal hR (by decide) S WB (fun i:Set.Iio a=>towerM C i.1)
      (towerM_limit Cp lim) Jlim hF (fun i=>towerM_mono Cp i.2) cof
    rw [←towerWall_eq lim.bot_lt] at res
    exact res

#print axioms towerWall_at_actual_index
end LogicUnity.CrossRepo.DotWalls3Transfinite
