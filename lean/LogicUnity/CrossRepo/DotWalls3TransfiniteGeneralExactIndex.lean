import LogicUnity.CrossRepo.DotWalls3TransfiniteComplete

/-! Exact wall-index change for the general indexed tower. The
starting index is arbitrary; the stage index is multiplied by
omega to the exponent, even if the stage's reach is supplied
from a higher-order wall enumeration. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open RnCarlsonRecurrence (AddIndecomp)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

variable {rows:Rows} {n:ℕ}

theorem indexed_tower_actual_index (hR:presents (· ≤ n) false rows) (hn:2≤n)
    {B H C J:O} (hB:AddIndecomp B) (hp:0 < H) (Cp:0 < C)
    (CB:C < thetaB rows B) (HC:lhB rows B C=H)
    (stage:∀ a,0 < a→a≤J→WallStage rows n (towerM H a) (indexedR rows B H a))
    (room:∀ a,0 < a→a≤J→indexedR rows B H a≤towerM H a)
    (within:∀ a≤J,indexedWall rows B H a < B) :
    ∀ a≤J, towerM C a < thetaB rows B ∧
      lhB rows B (towerM C a)=indexedWall rows B H a := by
  have roomAll:∀ a≤J,indexedR rows B H a≤towerM H a:=by
    intro a aj
    rcases eq_zero_or_pos a with rfl|ap
    · simp [indexedR,towerM,lhB_zero hR (by omega) hB.1]
    · exact room a ap aj
  intro a
  induction a using Ordinal.limitRecOn with
  | zero=>intro _;simpa [towerM,indexedWall] using And.intro CB HC
  | add_one a ih=>
    intro aJ
    have aj:a≤J:=(lt_add_one a).le.trans aJ
    have ap:0 < a+1:=zero_le.trans_lt (lt_add_one a)
    obtain ⟨idx,eq⟩:=ih aj
    have S:=stage _ ap aJ
    have WB:towerM H (a+1)+indexedR rows B H (a+1) < B:=by
      rw [←indexedWall_eq ap]
      exact within _ aJ
    have Wp:0 < indexedWall rows B H a:=
      (mul_pos hp (Ordinal.opow_pos _ Ordinal.omega0_pos)).trans_le (towerM_le_indexedWall rows B H a)
    have eqM:=indexedWall_mul_omega (roomAll a aj)
    rw [←eqM] at S WB
    have step:=stage_index_succ hR hn hB idx eq Wp S WB
    rw [show towerM C a*ω=towerM C (a+1) by unfold towerM;rw [mul_assoc,←Ordinal.opow_succ,Order.succ_eq_add_one],
      eqM,←indexedWall_eq ap] at step
    exact step
  | limit a lim ih=>
    intro aJ
    haveI:Small.{0} (Set.Iio a):=small_Iio _
    have S:=stage a lim.bot_lt aJ
    have WB:towerM H a+indexedR rows B H a < B:=by
      rw [←indexedWall_eq lim.bot_lt]
      exact within a aJ
    have Jlim:Order.IsSuccLimit (towerM C a):=
      Ordinal.isSuccLimit_mul_right Cp (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 lim.bot_lt.ne')
    have hF:∀ i:Set.Iio a,towerM C i.1 < thetaB rows B:=fun i=>
      (ih i.1 i.2 (i.2.le.trans aJ)).1
    have hW:∀ i:Set.Iio a,indexedWall rows B H i.1 < towerM H a:=by
      intro ⟨i,il⟩
      rcases eq_zero_or_pos i with rfl|ip
      · simpa [towerM,indexedWall] using towerM_mono hp lim.bot_lt
      · rw [indexedWall_eq ip]
        exact (indexed_tower_wall_lt_next hp (room i ip (il.le.trans aJ))).trans
          (towerM_mono hp (by simpa [Order.succ_eq_add_one] using lim.succ_lt il))
    have cof:(⨆ i:Set.Iio a,lhB rows B (towerM C i.1))=towerM H a:=by
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro i
        rw [(ih i.1 i.2 (i.2.le.trans aJ)).2]
        exact (hW i).le
      · rw [←towerM_limit hp lim]
        apply Ordinal.iSup_le
        intro i
        exact (towerM_le_indexedWall rows B H i.1).trans
          (by rw [←(ih i.1 i.2 (i.2.le.trans aJ)).2]; exact Ordinal.le_iSup _ i)
    have res:=stage_index_cofinal hR (by omega) S WB (fun i:Set.Iio a=>towerM C i.1)
      (towerM_limit Cp lim) Jlim hF (fun i=>towerM_mono Cp i.2) cof
    rw [←indexedWall_eq lim.bot_lt] at res
    exact res

#print axioms indexed_tower_actual_index
end LogicUnity.CrossRepo.DotWalls3Transfinite
