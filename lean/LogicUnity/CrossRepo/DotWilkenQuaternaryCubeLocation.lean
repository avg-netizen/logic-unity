import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeArithmetic
import LogicUnity.CrossRepo.DotWilkenAckermannFirstLocation
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalLocation

/-! Global readback of the first quaternary family, without a pre-Ackermann cutoff. -/
namespace LogicUnity.CrossRepo.DotWilkenQuaternaryCubeLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnCarlsonRow2Recurrence RnKappaRecursion
open AnswerCoreFirstChainThreshold
open RnTernaryVeblen (sec F F_normal F_pos)
open DotWilkenBridgeNativeSecondTower (G G_admits_limit G_eps)
open DotWilkenBridgeNativeCycleLimitRoom (idx_power)
open DotWilkenBridgeWeakCycleOrder (WeakCycle)
open DotWilkenFiniteOuterReadbackNative (native_outer_range)
open DotWilkenFiniteOuterReadbackCoverage (range_G_iff_all_finite)
open DotWilkenBridgePolyPhase (scale_power)
open WilkenLocation (Diagonal nextG diagonal_iff)
open DotWilkenThirdDiagonalLocation (tower_one threshold_zero_iff)
open DotWilkenQuaternaryCubeGeometry
open DotWilkenQuaternaryCubeArithmetic
open DotWilkenAckermannFirstLocation (HighHost high_forces_ack_range)
open DotWilkenAckermannEndpointExact (ackQ ackQ_eq)
open FiniteArityVeblen (Sec V V_cons V_zeros sec_props sec_zero)
noncomputable section
set_option maxHeartbeats 4000000

theorem all_weak_iff {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) :
    WeakCycle R a ↔ a∈Set.range G := by
  constructor
  · intro H
    apply range_G_iff_all_finite.2
    intro n
    apply native_outer_range hR n a AH H.2.1
    rw [scale_power H.2.1]
    exact ((isNormal_opow (one_lt_of_eps H.2.1)).monotone (natCast_lt_omega0 _).le).trans H.2.2
  · rintro ⟨i,rfl⟩
    have H := G_admits_limit hR i AH
    rw [idx_power (G_eps i)] at H
    exact ⟨AH,G_eps i,H⟩

theorem all_diagonal_iff {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) :
    Diagonal R a ↔ a∈Set.range nextG :=
  diagonal_iff hR (show nativeChainIndex 1≤nativeChainIndex 1 from le_rfl)
    (fun _ B=>all_weak_iff hR B) a AH

theorem cubeFamily_eq_deriv :
    cubeFamily=deriv (fun ξ=>Sec 1 (ω^·) ξ 0) := by
  have S : cubeFamily=Sec 2 F 1 := by
    funext i
    change V F (1::List.replicate 2 0) i=Sec 2 F 1 i
    have N := sec_props 2 F_normal F_pos 1
    rw [V_cons,List.length_replicate,V_zeros N.1 N.2.1]
  rw [S,show (1:O)=0+1 by simp,RnSmallVeblenOrdinal.sec_succ_eq 1 F_normal F_pos 0,sec_zero 2 F_normal F_pos]

theorem high_iff_cube_family {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) :
    HighHost R a ↔ a∈Set.range cubeFamily := by
  constructor
  · intro H
    rw [cubeFamily_eq_deriv]
    apply high_forces_ack_range hR (nativeChainIndex_lt_A 1) AH ?_ H
    intro b B J
    rw [tower_one]
    exact (all_diagonal_iff hR B).1 (threshold_zero_iff.1 J)
  · rintro ⟨i,rfl⟩
    have H := cube_family_admitted hR AH
    exact ⟨AH,H.2.1,(Ordinal.le_mul_left _ omega0_pos).trans ((ackQ_eq H.2.1).symm.trans_le H.2.2)⟩

theorem high_iff_cube_host {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) :
    HighHost R a ↔ CubeHost R a := by
  refine ⟨?_,?_⟩
  · intro H
    obtain ⟨i,rfl⟩ := (high_iff_cube_family hR AH).1 H
    exact cube_family_admitted hR AH
  · intro H
    exact ⟨AH,H.2.1,(Ordinal.le_mul_left _ omega0_pos).trans ((ackQ_eq H.2.1).symm.trans_le H.2.2)⟩

#print axioms all_weak_iff
#print axioms all_diagonal_iff
#print axioms high_iff_cube_family
#print axioms high_iff_cube_host
end
end LogicUnity.CrossRepo.DotWilkenQuaternaryCubeLocation

