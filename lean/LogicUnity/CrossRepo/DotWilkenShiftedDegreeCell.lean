import LogicUnity.CrossRepo.DotWilkenShiftedDegreeMark
import LogicUnity.CrossRepo.DotWilkenMixedLeadingMark

namespace LogicUnity.CrossRepo.DotWilkenShiftedDegreeCell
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


open DotWilkenShiftedDegreeRaw DotWilkenFiniteDegreeGrid DotWilkenPolynomialGrid DotWilkenPolynomialFan
open DotWilkenDegreeExhaustDigits (degree_factor_pos)
open DotWilkenLimitInnerFan (InnerFan)

def shiftCellStart (R : Rows) (a ξ g : O) (d : ℕ) (c : O) : O := nuVal R a ξ+a*shiftedExp a g d c
def shiftCellLast (R : Rows) (a ξ g : O) (d : ℕ) (c : O) : O := nuVal R a ξ+a*(shiftedExp a g d c+d)
def shiftCellTop (R : Rows) (a ξ g : O) (d : ℕ) (c : O) : O := shiftCellLast R a ξ g d c+lhVal (logend c)

theorem shift_cell_below_later {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ g k b : O} {d : ℕ} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (DP : 0 < d) (K : k < b) (B : b < a) :
    shiftCellTop R a ξ g d k < shiftCellStart R a ξ g d b := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have F := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have RL := (lhVal_lt_kappaVal_of_lt hR ((logend_le_self k).trans_lt (K.trans B)) AA).trans_eq F
  have ap := (one_lt_of_eps E).pos
  have P : (d:O)+1 < degreeFactor a d :=
    ((natCast_lt_omega0 (d+1)).trans_le (omega0_le_of_opow_self E)).trans_eq' (Nat.cast_succ d).symm |>.trans_le
      (degree_factor_above E DP)
  rw [shiftCellTop,shiftCellLast,shiftCellStart,add_assoc _ (a*_) (lhVal _)]
  apply (add_lt_add_iff_left _).2
  calc
    _ < a*(shiftedExp a g d k+d)+a := (add_lt_add_iff_left _).2 RL
    _ = a*(shiftedExp a g d k+(d+1:O)) := by rw [←mul_add_one,add_assoc]
    _ < a*shiftedExp a g d (k+1) := (isNormal_mul_right ap).strictMono (by
      rw [shiftedExp,shiftedExp,mul_add_one,add_assoc]
      exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 P))
    _ ≤ _ := mul_le_mul_right ((add_le_add_iff_left _).2
      (mul_le_mul_right (add_one_le_of_lt K) _)) _
theorem shift_cell_realize {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ g k : O} {N d : ℕ} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (DP : 0<d) (G0 : PrefixGrid a g N)
    (Q : ξ ≤ muVal R a) (KP : 0 < k) (K : k < a)
    (B : shiftCellTop R a ξ g d k∈blockJBar R a ξ) :
    let v := nuVal R a ξ
    let p := shiftCellStart R a ξ g d k
    let u := shiftCellLast R a ξ g d k
    let e := shiftCellTop R a ξ g d k
    InnerFan R v p d u ∧ u ≤ e ∧ R 2 v p ∧ R 1 p e := by
  let v := nuVal R a ξ
  let p := shiftCellStart R a ξ g d k
  let u := shiftCellLast R a ξ g d k
  let e := shiftCellTop R a ξ g d k
  let j := shiftedExp a g d k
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
  have PU : p ≤ u := (add_le_add_iff_left _).2 (mul_le_mul_right le_self_add a)
  have UE : u ≤ e := le_self_add
  have Raw : ReachWall (rel1 a) (a*j) (a*(j+d)+ρ) := by
    have H := (shifted_grid_wall E DP G0 KP K).2.2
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
    have B' : v+kappaVal R a*(j+d)+kappaVal R ρ∈blockJBar R a ξ := by rw [F]; exact BK
    have G := (native_grid_to_residual hR AA E Q (i:=j) (j:=j+d)
      (show 0 < j from (mul_pos (degree_factor_pos a d) KP).trans_le le_add_self) RK B').1.2
    rw [kIndex_kappaVal hR (RA.trans AA)] at G
    exact (by simpa only [F,p,u,shiftCellStart,shiftCellLast] using G Raw.1)
  have UB : u∈blockJBar R a ξ := bar_bounds B le_self_add UE
  exact ⟨native_fan_realize_at_grid hR AH E Q (i:=j) d UB, UE, RT j (PU.trans UE), (laws hR).trans Rp Rk⟩
#print axioms shift_cell_realize
end
end LogicUnity.CrossRepo.DotWilkenShiftedDegreeCell
