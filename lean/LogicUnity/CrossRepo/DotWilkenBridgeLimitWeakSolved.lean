import LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakBootstrap
import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartLimit

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakSolved
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeLimitWeakBootstrap
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder DotWilkenBridgeUniformRestartArithmetic
open DotWilkenBridgeUniformRestartComparison DotWilkenBridgeUniformRestartReduction
open DotWilkenBridgeUniformRestartLimit
open DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeNativeSecondTower (G G_eps G_normal G_admits_limit)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeStrictRoomOrder
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2800000

theorem actual_weak_order_through_first_limit {R : Rows} (hR : presents (·≤2) false R) :
    IsLeast {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ limitPhaseIndex b≤muVal R b} limitBranchPoint ∧
      ∀ b≤limitBranchPoint,WeakCycle R b ↔ b∈Set.range G := by
  have FL : limitBranchPoint≤nativeChainIndex 1 := limit_branch_point_below_host.le
  have F := native_reaches_limit_phase_by_limit_branch hR
  have E : IsEps limitBranchPoint := by
    have Z : G limitBranchPoint=limitBranchPoint := by
      simpa only [branch,Nat.cast_zero,veblenWith_zero] using limit_branch_fixed_by_finite 0
    change (ω:O)^limitBranchPoint=limitBranchPoint
    exact (congrArg ((ω:O)^·) Z.symm).trans ((G_eps limitBranchPoint).trans Z)
  let P := {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ limitPhaseIndex b≤muVal R b}
  let T := sInf P
  have M : IsLeast P T := isLeast_csInf ⟨limitBranchPoint,FL,E,F⟩
  have B : T≤limitBranchPoint := M.2 ⟨FL,E,F⟩
  have H : T<nativeChainIndex 1 := B.trans_lt limit_branch_point_below_host
  obtain ⟨TH,TE,TM⟩ := M.1
  have TS := phase_cycle_strict ((limit_phase_iff_all_finite TH TE).1 TM 0)
  have TW : WeakCycle R T := ⟨TH,TE,TS.2.2.le⟩
  obtain ⟨j,_,⟨e⟩⟩ := exists_weak_cycle_order R T
  have Native (b : O) (A : b≤T) (W : WeakCycle R b) : b∈Set.range G := by
    let q : WeakCycleUpTo R T := ⟨b,A,W⟩
    have Z := (first_all_finite_host_weak_branch_and_seeds hR H TW
      (fun b B E M0=>B.not_ge (M.2 ⟨B.le.trans TH,E,M0⟩)) e q).1
    exact ⟨(e q).1,Z.symm⟩
  have Eq : T=limitBranchPoint := B.eq_of_not_lt fun C=>by
    obtain ⟨b,A,W,X⟩ := any_early_limit_phase_requires_extra_weak hR C TE TM
    exact X (Native b A W)
  refine ⟨Eq ▸ M,fun b A=>⟨Native b (A.trans_eq Eq.symm),?_⟩⟩
  rintro ⟨i,rfl⟩
  have B : G i≤nativeChainIndex 1 := A.trans FL
  exact ⟨B,G_eps i,(idx_power (G_eps i)).symm.trans_le (G_admits_limit hR i B)⟩

theorem all_finite_native_phase_sets_exact_through_first_limit {R : Rows}
    (hR : presents (·≤2) false R) {b : O} (B : b≤limitBranchPoint) (n : ℕ) :
    PhaseCycle R n b ↔ b∈Set.range (branch (n+1)) :=
  finite_native_phase_exactly_arithmetic_if_weak_order_exact hR limit_branch_point_below_host.le
    (actual_weak_order_through_first_limit hR).2 n b B

theorem exact_finite_branch_native_mu {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {i : O} (B : branch (n+1) i<branch (n+1+1) 0) :
    let a := branch (n+1) i
    muVal R a=phaseIndex a n ∧ muVal R a=muBase 1 a := by
  let a := branch (n+1) i
  have W : branch (n+1+1) 0≤limitBranchPoint :=
    ((branch_normal (n+1+1)).monotone zero_le).trans_eq (limit_branch_fixed_by_finite (n+1+1))
  have AL := B.trans_le W
  have AH := AL.trans limit_branch_point_below_host
  have E := branch_eps (n+1) i
  have Low := (all_finite_native_phase_sets_exact_through_first_limit hR AL.le n).2 ⟨i,rfl⟩
  have Up : muVal R a≤phaseIndex a n := by
    by_contra! N
    have Next := phaseIndex_succ_le_of_lt hR (AH.trans (nativeChainIndex_lt_A 1)) E N
    obtain ⟨j,J⟩ := (all_finite_native_phase_sets_exact_through_first_limit hR AL.le (n+1)).1
      ⟨AH.le,E,Next⟩
    exact B.not_ge (((branch_normal _).monotone (zero_le (a:=j))).trans_eq J)
  have Ar := finite_branch_repaired_mu B
  have Re : muBase 1 a=phaseIndex a n := by
    simpa only [phaseIndex,phaseExp,Nat.cast_succ,add_assoc] using Ar
  exact ⟨Up.antisymm Low.2.2,Up.antisymm Low.2.2 |>.trans Re.symm⟩

#print axioms actual_weak_order_through_first_limit
#print axioms all_finite_native_phase_sets_exact_through_first_limit
#print axioms exact_finite_branch_native_mu
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakSolved
