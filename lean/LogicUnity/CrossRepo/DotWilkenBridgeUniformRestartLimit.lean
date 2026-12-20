import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
import LogicUnity.CrossRepo.HeightChainUpperBHO

namespace LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartLimit
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder DotWilkenBridgeUniformRestartArithmetic
open DotWilkenBridgeUniformRestartComparison DotWilkenBridgeUniformRestartReduction
open DotWilkenBridgeNativeSecondTower (G G_normal)
open DotWilkenBridgeWeakCycleOrder
open HeightThetaSvo hiding O
open FiniteArityVeblen (V V_lt_svo)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open DotWilkenBridgeSecondTowerTheta (point point_eps point_lt_smallVeblen)
open private omega_lt_epsilon from LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerTheta
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2400000

def limitBranchPoint : O := veblenWith G ω 0

def limitPhaseIndex (a : O) : O := (ω:O)^(a*ω+ω)

theorem limit_branch_point_below_svo : limitBranchPoint<smallVeblenOrdinal := by
  have W := (omega_lt_epsilon point_eps).trans point_lt_smallVeblen
  rw [show limitBranchPoint=V (ω^·) [ω,ω] 0 by
    simp [limitBranchPoint,G,V,FiniteArityVeblen.sec_zero_len]]
  apply V_lt_svo
  · intro c C
    simp only [List.mem_cons,List.not_mem_nil,or_false] at C
    rcases C with rfl|rfl <;> exact W
  · exact omega0_pos.trans W

theorem limit_branch_point_below_host : limitBranchPoint<nativeChainIndex 1 := by
  rw [HeightChainUpper.host,towerID_eq_thetaSup]
  exact limit_branch_point_below_svo.trans
    (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

theorem limit_phase_index_sup (a : O) : (⨆ n : ℕ,phaseIndex a n)=limitPhaseIndex a := by
  change (⨆ n : ℕ,(ω:O)^phaseExp a n)=(ω:O)^(a*ω+ω)
  have η : (⨆ n : ℕ,phaseExp a n)=a*ω+ω := by
    have B : (⨆ n : ℕ,(n:O)+1)=ω := by
      apply le_antisymm
      · exact Ordinal.iSup_le fun n=> (isSuccLimit_omega0.add_one_lt (natCast_lt_omega0 n)).le
      · apply le_of_forall_lt
        intro t T
        obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 T
        exact N.trans_lt ((lt_add_one (n:O)).trans_le (Ordinal.le_iSup (fun n : ℕ=>(n:O)+1) n))
    simp only [phaseExp,add_assoc]
    rw [←(isNormal_add_right (a*ω)).map_iSup Ordinal.bddAbove_of_small,B]
  rw [←(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,η]

theorem limit_phase_iff_all_finite {R : Rows} {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) :
    limitPhaseIndex a≤muVal R a ↔ ∀ n : ℕ,PhaseCycle R n a := by
  rw [←limit_phase_index_sup]
  exact ⟨fun H n=>⟨AH,E,(Ordinal.le_iSup _ n).trans H⟩,fun H=>Ordinal.iSup_le fun n=>(H n).2.2⟩

theorem limit_branch_fixed_by_finite (n : ℕ) : branch n limitBranchPoint=limitBranchPoint :=
  (mem_range_veblenWith G_normal omega0_ne_zero).1 ⟨0,rfl⟩ (n:O) (natCast_lt_omega0 n)

theorem native_reaches_limit_phase_by_limit_branch {R : Rows} (hR : presents (·≤2) false R) :
    limitPhaseIndex limitBranchPoint≤muVal R limitBranchPoint := by
  have F (n : ℕ) : PhaseCycle R n limitBranchPoint := by
    have X := limit_branch_fixed_by_finite (n+1)
    exact X ▸ phase_cycle_at_all_arithmetic_branch_sites hR n limitBranchPoint
      (X.trans_le limit_branch_point_below_host.le)
  exact (limit_phase_iff_all_finite (F 0).1 (F 0).2.1).2 F

theorem any_early_limit_phase_requires_extra_weak {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<limitBranchPoint) (E : IsEps a) (P : limitPhaseIndex a≤muVal R a) :
    ∃ b≤a,WeakCycle R b ∧ b∉Set.range G := by
  by_contra! H
  have AH := B.trans limit_branch_point_below_host
  have C (n : ℕ) := (limit_phase_iff_all_finite AH.le E).1 P n
  have allRanges (n : ℕ) : a∈Set.range (branch (n+1)) := by
    by_contra! X
    obtain ⟨b,BA,W,N⟩ := any_extra_finite_restart_requires_an_extra_native_weak_carrier hR (C n) X
    exact N (H b BA W)
  have Fix (j : O) (J : j<ω) : veblenWith G j a=a := by
    obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 J
    rw [N]
    exact (range_branch_next_iff_fixed n a).1 (allRanges n)
  obtain ⟨i,I⟩ := (mem_range_veblenWith G_normal omega0_ne_zero).2 Fix
  exact B.not_ge (((isNormal_veblenWith G_normal ω).monotone (zero_le (a:=i))).trans_eq I)

#print axioms native_reaches_limit_phase_by_limit_branch
#print axioms any_early_limit_phase_requires_extra_weak
end
end LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartLimit
