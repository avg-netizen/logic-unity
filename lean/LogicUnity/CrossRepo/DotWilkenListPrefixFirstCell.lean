import LogicUnity.CrossRepo.DotWilkenListPrefixFirstMark
import LogicUnity.CrossRepo.DotWilkenShiftedDegreeMark
import LogicUnity.CrossRepo.DotWilkenMixedLeadingMark

namespace LogicUnity.CrossRepo.DotWilkenListPrefixFirstCell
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

open DotWilkenListPrefixFirstMark DotWilkenShiftedDegreeCell
theorem initial_cell_realize {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ k : O} {d : ℕ} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (DP : 0 < d)
    (Q : ξ ≤ muVal R a) (KP : 0 < k) (K : k < a)
    (B : shiftCellTop R a ξ 0 d k∈blockJBar R a ξ) :
    let v := nuVal R a ξ
    let p := shiftCellStart R a ξ 0 d k
    let u := shiftCellLast R a ξ 0 d k
    let e := shiftCellTop R a ξ 0 d k
    InnerFan R v p d u ∧ u ≤ e ∧ R 2 v p ∧ R 1 p e := by
  let v := nuVal R a ξ
  let p := shiftCellStart R a ξ 0 d k
  let u := shiftCellLast R a ξ 0 d k
  let e := shiftCellTop R a ξ 0 d k
  let j := shiftedExp a 0 d k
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
    have H := (initial_grid_wall E DP KP K).2.2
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
#print axioms initial_cell_realize
end
end LogicUnity.CrossRepo.DotWilkenListPrefixFirstCell
