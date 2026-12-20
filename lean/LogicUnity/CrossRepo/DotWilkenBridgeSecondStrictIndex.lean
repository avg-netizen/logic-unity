import LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleDemandNormal
import LogicUnity.CrossRepo.DotWilkenBridgeWideRestartDegree

namespace LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictIndex
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeWideRestartLandmarks DotWilkenBridgeWideRestartDegree
open DotWilkenBridgeTransfiniteOrdinaryAdvance
open DotWilkenBridgePromotedRank (ordinary_successor_sup_sections)
open DotWilkenBridgePolyPhase (phase phase_power exponent_lt_corridor)
open AnswerCoreFirstChainThreshold
noncomputable section

def NextStrict (R : Rows) (a : O) : Prop :=
  point<a ∧ WeakCycle R a ∧ a^ω<muVal R a

theorem next_strict_exists {R : Rows} (hR : presents (·≤2) false R) :
    ∃ a, IsLeast {b : O | NextStrict R b} a := by
  let a := nativeChainIndex 1
  have E : IsEps a := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1.2.1
  have P : point<a := (first_strict_native_restart_eq_arithmetic hR).symm.trans_lt
    (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have H : a^ω<muVal R a := (omega_power_lt_next_epsilon E).trans_eq
    (NativeMuFirstLevel.nativeChainIndex_one_data hR).2.1.symm
  exact ⟨_,isLeast_csInf ⟨a,P,⟨le_rfl,E,H.le⟩,H⟩⟩

theorem exact_between_point_and_next_strict {R : Rows} {s a : O}
    (M : IsLeast {b : O | NextStrict R b} s) (P : point<a) (AS : a<s)
    (W : WeakCycle R a) : muVal R a=a^ω :=
  (le_of_not_gt (fun LT=>AS.not_ge (M.2 ⟨P,W,LT⟩))).antisymm W.2.2

theorem weak_after_wide_seed_bounds_next_G {R : Rows}
    (hR : presents (·≤2) false R) {i a : O}
    (S : DotWilkenBridgeWideSeedFamily.WideSeed R (G i))
    (P : G i<a) (W : WeakCycle R a) : G (i+1)≤a := by
  obtain ⟨AH,E,M⟩ := W
  rw [ordinary_successor_sup_sections]
  apply Ordinal.iSup_le
  intro n
  apply native_degree_above_wide_seed_bounds_section hR S AH E P
  rw [phase_power E]
  rw [←idx_power E] at M
  exact ((opow_le_opow_right omega0_pos (exponent_lt_corridor E (n+1) (one_lt_of_eps E)).le).trans M)

#print axioms next_strict_exists
#print axioms exact_between_point_and_next_strict
#print axioms weak_after_wide_seed_bounds_next_G
end
end LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictIndex
