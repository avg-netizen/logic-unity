import LogicUnity.CrossRepo.DotWilkenMixedLeadingMark

namespace LogicUnity.CrossRepo.DotWilkenMixedLeadingCell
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

def leadCellStart (R : Rows) (a ξ k : O) : O := nuVal R a ξ+a*headExp a k
def leadCellMiddle (R : Rows) (a ξ k : O) : O := nuVal R a ξ+a*(headExp a k+1)
def leadCellLast (R : Rows) (a ξ k : O) : O := nuVal R a ξ+a*(headExp a k+2)
def leadCellTop (R : Rows) (a ξ k : O) : O := leadCellLast R a ξ k+lhVal (logend k)

theorem lead_cell_below_later {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ k b : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (K : k < b) (B : b < a) :
    leadCellTop R a ξ k < leadCellStart R a ξ b := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have F := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have RL := (lhVal_lt_kappaVal_of_lt hR ((Wilken2021.logend_le_self k).trans_lt (K.trans B)) AA).trans_eq F
  have ap := (one_lt_of_eps E).pos
  have P : (3:O) < DotWilkenAckermannEndpointRaw.ackExp a :=
    ((natCast_lt_omega0 3).trans_le (omega0_le_of_opow_self E)).trans_le
    ((mul_one a).symm.trans_le (mul_le_mul_right (one_lt_of_eps E).le a))
  rw [leadCellTop,leadCellLast,leadCellStart,add_assoc _ (a*_) (lhVal _)]
  apply (add_lt_add_iff_left _).2
  calc
    _ < a*(headExp a k+2)+a := (add_lt_add_iff_left _).2 RL
    _ = a*(headExp a k+3) := by rw [←mul_add_one,add_assoc,show (2:O)+1=3 by norm_num]
    _ < a*headExp a (k+1) := (isNormal_mul_right ap).strictMono (by
      rw [headExp,headExp,mul_add_one]
      exact (add_lt_add_iff_left _).2 P)
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right (add_one_le_of_lt K) _) _

/-- Relative and native realizability agree at a positive leading cell.
The only placement hypothesis is that its asserted top is in the actual bar. -/
theorem lead_cell_realize {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ k : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (Q : ξ ≤ muVal R a) (KP : 0 < k) (K : k < a)
    (B : leadCellTop R a ξ k∈blockJBar R a ξ) :
    let v := nuVal R a ξ
    let p := leadCellStart R a ξ k
    let t := leadCellMiddle R a ξ k
    let u := leadCellLast R a ξ k
    let e := leadCellTop R a ξ k
    p < t ∧ t < u ∧ u ≤ e ∧ R 2 v p ∧ R 2 v t ∧ R 2 v u ∧ R 1 p e := by
  let v := nuVal R a ξ
  let p := leadCellStart R a ξ k
  let t := leadCellMiddle R a ξ k
  let u := leadCellLast R a ξ k
  let e := leadCellTop R a ξ k
  let d := headExp a k
  let ρ := logend k
  let w := kappaVal R ρ
  have RA : ρ < a := (Wilken2021.logend_le_self k).trans_lt K
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have F := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have DV : a∣v := (congrArg (fun k=>k∣v) F).mp V.2.1
  have DU : a∣u := dvd_add DV (dvd_mul_right _ _)
  have RL : lhVal ρ < a := (lhVal_lt_kappaVal_of_lt hR RA AA).trans_eq F
  have RK : w < kappaVal R a := kappaVal_strictMono hR RA AA
  have UK : u+w ≤ e := (add_le_add_iff_left _).2 (kappaVal_le_lhVal hR (RA.trans AA))
  have PT : p < t := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono (lt_add_one d))
  have TU : t < u := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono
    ((add_lt_add_iff_left _).2 (by norm_num : (1:O) < 2)))
  have UE : u ≤ e := le_self_add
  have Raw : ReachWall (rel1 a) (a*d) (a*(d+2)+ρ) := by
    have H := (raw_head_grid E KP K).2.2
    rw [mul_add,add_assoc]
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
    have B' : v+kappaVal R a*(d+2)+kappaVal R ρ∈blockJBar R a ξ := by rw [F]; exact BK
    have G := (native_grid_to_residual hR AA E Q (i:=d) (j:=d+2)
      (show 0 < d from mul_pos (mul_pos a1.pos a1.pos) KP) RK B').1.2
    rw [kIndex_kappaVal hR (RA.trans AA)] at G
    exact (by simpa only [F,p,u,leadCellStart,leadCellLast] using G Raw.1)
  exact ⟨PT,TU,UE,RT _ ((PT.trans TU).le.trans UE),RT _ (TU.le.trans UE),RT _ UE,(laws hR).trans Rp Rk⟩

#print axioms lead_cell_realize
end
end LogicUnity.CrossRepo.DotWilkenMixedLeadingCell
