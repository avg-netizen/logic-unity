import LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleDemandNormal
import LogicUnity.CrossRepo.DotWilkenBridgeWideRestartDegree

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictIndex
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

def NextStrictAfter (R : Rows) (p a : O) : Prop :=
  p<a ∧ WeakCycle R a ∧ a^ω<muVal R a

theorem next_strict_after_exists {R : Rows} (hR : presents (·≤2) false R)
    {p : O} (PH : p<nativeChainIndex 1) :
    ∃ a, IsLeast {b : O | NextStrictAfter R p b} a := by
  let a := nativeChainIndex 1
  have E : IsEps a := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1.2.1
  have H : a^ω<muVal R a := (omega_power_lt_next_epsilon E).trans_eq
    (NativeMuFirstLevel.nativeChainIndex_one_data hR).2.1.symm
  exact ⟨_,isLeast_csInf ⟨a,PH,⟨le_rfl,E,H.le⟩,H⟩⟩

theorem exact_between_base_and_next_strict {R : Rows} {p s a : O}
    (M : IsLeast {b : O | NextStrictAfter R p b} s) (P : p<a) (AS : a<s)
    (W : WeakCycle R a) : muVal R a=a^ω :=
  (le_of_not_gt (fun LT=>AS.not_ge (M.2 ⟨P,W,LT⟩))).antisymm W.2.2

#print axioms next_strict_after_exists
#print axioms exact_between_base_and_next_strict
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictIndex
