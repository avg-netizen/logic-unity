import LogicUnity.CrossRepo.DotWilkenBridgeWideRestartLandmarks
import LogicUnity.CrossRepo.DotWilkenBridgeStrictCycleReflection

namespace LogicUnity.CrossRepo.DotWilkenBridgeNextCycleNative
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point)
open DotWilkenBridgeWideRestartDegree DotWilkenBridgeWideRestartLandmarks
open DotWilkenBridgeStrictCycleReflection
open DotWilkenBridgePromotedRank (ordinary_successor_sup_sections)
open DotWilkenBridgePolyPhase (phase phase_power exponent_lt_corridor)
open HeightStopsTerminalCaps (nextEps)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2000000

theorem every_weak_cycle_after_first_restart_bounds_next_cycle {R : Rows}
    (hR : presents (·≤2) false R) {a : O}
    (AH : a≤nativeChainIndex 1) (E : IsEps a) (P : point<a) (M : a^ω≤muVal R a) :
    G (point+1)≤a := by
  have V := ordinary_successor_sup_sections point
  rw [V]
  apply Ordinal.iSup_le
  intro n
  rw [show G point=point from nextCheck_fixed]
  have Pow : (ω:O)^(a*ω)=a^ω := by rw [opow_mul,E]
  have Deg : phase a (n+1) 1≤muVal R a := by
    rw [phase_power E]
    exact ((opow_le_opow_right omega0_pos (exponent_lt_corridor E (n+1) (one_lt_of_eps E)).le).trans_eq Pow).trans M
  exact every_degree_above_first_restart_bounds_next_section hR AH E P n Deg

theorem first_native_cycle_after_point_is_exact {R : Rows}
    (hR : presents (·≤2) false R) :
    let a := G (point+1)
    IsLeast {b : O | point<b ∧ b≤nativeChainIndex 1 ∧ IsEps b ∧ b^ω≤muVal R b} a ∧
      muVal R a=a^ω ∧ a<nativeChainIndex 1 := by
  let a := G (point+1)
  have E : IsEps a := G_eps _
  have PA : point<a := (show G point=point from nextCheck_fixed).symm.trans_lt (G_normal.strictMono (lt_add_one point))
  have AH : a≤nativeChainIndex 1 := first_three_chain_wall_bounds_next_cycle hR
  have Pow : (ω:O)^(a*ω)=a^ω := by rw [opow_mul,E]
  have Low : a^ω≤muVal R a := Pow.symm.trans_le (G_admits_limit hR _ AH)
  have Least : IsLeast {b : O | point<b ∧ b≤nativeChainIndex 1 ∧ IsEps b ∧ b^ω≤muVal R b} a :=
    ⟨⟨PA,AH,E,Low⟩,fun _ X=>every_weak_cycle_after_first_restart_bounds_next_cycle hR X.2.1 X.2.2.1 X.1 X.2.2.2⟩
  have Up : muVal R a≤a^ω := le_of_not_gt fun S=>by
    obtain ⟨b,PB,BA,EB,H⟩ := strict_cycle_has_cofinal_donors hR AH E S point 0 PA (one_lt_of_eps E).pos
    have LB : b^ω≤muVal R b := H.elim le_of_lt (fun J=>J.1.ge)
    exact BA.not_ge (Least.2 ⟨PB,BA.le.trans AH,EB,LB⟩)
  have MH := (NativeMuFirstLevel.nativeChainIndex_one_data hR).2.1.ge
  refine ⟨Least,Up.antisymm Low,AH.lt_of_ne ?_⟩
  rintro h
  exact ((omega_power_lt_next_epsilon E).trans_le (show nextEps a≤muVal R a from h ▸ MH)).not_ge Up

#print axioms every_weak_cycle_after_first_restart_bounds_next_cycle
#print axioms first_native_cycle_after_point_is_exact
end
end LogicUnity.CrossRepo.DotWilkenBridgeNextCycleNative
