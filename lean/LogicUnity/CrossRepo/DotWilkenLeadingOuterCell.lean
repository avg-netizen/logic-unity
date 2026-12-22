import LogicUnity.CrossRepo.DotWilkenLeadingOuterRead
import LogicUnity.CrossRepo.DotWilkenMixedLeadingMark

namespace LogicUnity.CrossRepo.DotWilkenLeadingOuterCell
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnKappaIndex (laws)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible RnCarlsonRecurrence
open AnswerCoreFirstChainThreshold
open DotWilkenMixedLeadingGeometry
open DotWilkenBridgeNativeCellFold (bar_bounds)
open DotWilkenBridgeGridCoordinates
open DotWilkenBridgeRankedCapRaw (ReachWall)
open RnSerialCalibration (rows_refl)
noncomputable section
set_option maxHeartbeats 8000000

open DotWilkenLeadingOuterRead (mixedOuterNext)
def mixedCellStart (R : Rows) (a ξ k c : O) : O := nuVal R a ξ+a*mixExp a k c
def mixedCellTop (R : Rows) (a ξ k c : O) : O := mixedOuterNext R a ξ k c+lhVal (logend c)

theorem mixed_cell_below_later {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ k c b : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (K : c < b) (B : b < a) :
    mixedCellTop R a ξ k c < mixedCellStart R a ξ k b := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have F := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have RL := (lhVal_lt_kappaVal_of_lt hR ((Wilken2021.logend_le_self c).trans_lt (K.trans B)) AA).trans_eq F
  have ap := (one_lt_of_eps E).pos
  have P : (2:O) < a := (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)
  rw [mixedCellTop,mixedOuterNext,mixedCellStart,add_assoc _ (a*_) (lhVal _)]
  apply (add_lt_add_iff_left _).2
  calc
    _ < a*(mixExp a k c+1)+a := (add_lt_add_iff_left _).2 RL
    _ = a*(mixExp a k c+2) := by rw [←mul_add_one,add_assoc,show (1:O)+1=2 by norm_num]
    _ < a*mixExp a k (c+1) := (isNormal_mul_right ap).strictMono (by
      rw [mixExp,mixExp,mul_add_one,add_assoc]
      exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 P))
    _ ≤ _ := mul_le_mul_right ((add_le_add_iff_left _).2 (mul_le_mul_right (add_one_le_of_lt K) a)) a

/-- Relative and native realizability agree at a positive leading cell.
The only placement hypothesis is that its asserted top is in the actual bar. -/
theorem mixed_cell_realize {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ k c : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (Q : ξ ≤ muVal R a) (KP : 0 < k) (K : k < a) (CP : 0 < c) (C : c < a)
    (B : mixedCellTop R a ξ k c∈blockJBar R a ξ) :
    let v := nuVal R a ξ
    let p := mixedCellStart R a ξ k c
    let u := mixedOuterNext R a ξ k c
    let e := mixedCellTop R a ξ k c
    p < u ∧ u ≤ e ∧ R 2 v p ∧ R 2 v u ∧ R 1 p e := by
  let v := nuVal R a ξ
  let p := mixedCellStart R a ξ k c
  let u := mixedOuterNext R a ξ k c
  let e := mixedCellTop R a ξ k c
  let d := mixExp a k c
  let ρ := logend c
  let w := kappaVal R ρ
  have RA : ρ < a := (Wilken2021.logend_le_self c).trans_lt C
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have F := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have DV : a∣v := (congrArg (fun k=>k∣v) F).mp V.2.1
  have DU : a∣u := dvd_add DV (dvd_mul_right _ _)
  have RL : lhVal ρ < a := (lhVal_lt_kappaVal_of_lt hR RA AA).trans_eq F
  have RK : w < kappaVal R a := kappaVal_strictMono hR RA AA
  have UK : u+w ≤ e := (add_le_add_iff_left _).2 (kappaVal_le_lhVal hR (RA.trans AA))
  have PU : p < u := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono (lt_add_one d))
  have UE : u ≤ e := le_self_add
  have Raw : ReachWall (rel1 a) (a*d) (a*(d+1)+ρ) := by
    have H := (raw_mixed_grid E KP K CP C).2.2
    rw [mul_add,mul_one,add_assoc]
    exact H
  have BK : u+w∈blockJBar R a ξ := bar_bounds B (le_self_add.trans le_self_add) UK
  have Rk : R 1 (u+w) e := by
    rcases eq_zero_or_pos ρ with Z|P
    · change R 1 (u+kappaVal R ρ) (u+lhVal ρ)
      rw [Z,kappaVal_zero hR,lhVal_zero,add_zero]
      exact (rows_refl hR) (by decide : 0 < (1:ℕ)) (by decide : (1:ℕ) ≤ 2) u
    · obtain ⟨j,J⟩ := DU
      change R 1 (u+kappaVal R ρ) (u+lhVal ρ)
      rw [J]
      simpa only [F] using (smallInterval_recurrence hR a1 AA ai j _ _
        (P.trans_le (le_kappaVal hR (RA.trans AA))) (kappaVal_le_lhVal hR (RA.trans AA))
        (RL.le.trans_eq F.symm)).1.2 (kappaVal_spec hR (RA.trans AA)).2.1.1
  have RT (j : O) (J : v+a*j ≤ e) : R 2 v (v+a*j) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds B le_self_add J,by rw [F]; exact dvd_add DV (dvd_mul_right _ _)⟩
  have Rp : R 1 p (u+w) := by
    have B' : v+kappaVal R a*(d+1)+kappaVal R ρ∈blockJBar R a ξ := by rw [F]; exact BK
    have G := (native_grid_to_residual hR AA E Q (i:=d) (j:=d+1)
      (show 0 < d from (mul_pos (mul_pos a1.pos a1.pos) KP).trans_le le_self_add) RK B').1.2
    rw [kIndex_kappaVal hR (RA.trans AA)] at G
    exact (by simpa only [F,p,u,mixedCellStart,mixedOuterNext] using G Raw.1)
  exact ⟨PU,UE,RT _ (PU.le.trans UE),RT _ UE,(laws hR).trans Rp Rk⟩

#print axioms mixed_cell_realize
end
end LogicUnity.CrossRepo.DotWilkenLeadingOuterCell
