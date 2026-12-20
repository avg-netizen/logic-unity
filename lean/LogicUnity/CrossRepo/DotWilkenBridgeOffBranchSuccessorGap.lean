import LogicUnity.CrossRepo.DotWilkenBridgeFirstOffBranchIsolated
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleFromFiniteCarry
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryCutoffExact

namespace LogicUnity.CrossRepo.DotWilkenBridgeOffBranchSuccessorGap
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeSecondTower (G G_normal)
open DotWilkenBridgeSecondTowerTheta (point)
open private G_eq_V from LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch
open DotWilkenBridgeFirstRestartUpper (first_native_restart_le_point)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeCycleFromFiniteCarry
open DotWilkenBridgeTernaryCutoffExact
open DotWilkenBridgeFirstOffBranchIsolated
open DotWilkenBridgePureLimitTail
open AnswerCoreFirstChainThreshold
open RnTernaryVeblen (phiOmega00)
open private normal_below_restart_exceeds_early_epsilon from LogicUnity.CrossRepo.DotWilkenBridgeEarlyRestartHasExtraHosts
noncomputable section

theorem nonbranch_epsilon_in_unique_successor_gap {a : O} (E : IsEps a)
    (P : a<point) (A0 : G 0≤a) (Oa : a∉Set.range G) :
    ∃! i, G i<a ∧ a<G (i+1) := by
  obtain ⟨j,_,J⟩ := normal_below_restart_exceeds_early_epsilon E P
  let m := sInf {j | a≤G j}
  have I : IsLeast {j | a≤G j} m := isLeast_csInf ⟨j,J.le⟩
  have Am : a<G m := (show a≤G m from I.1).lt_of_ne (fun e=>Oa ⟨m,e.symm⟩)
  have cut (i : O) (L : i<m) : G i<a := lt_of_not_ge (fun N=>L.not_ge (I.2 N))
  rcases Ordinal.zero_or_succ_or_isSuccLimit m with Z|⟨i,S⟩|L
  · exact False.elim (A0.not_gt (Am.trans_eq (congrArg G Z)))
  · have up : a<G (i+1) := Am.trans_eq (congrArg G S.symm |>.trans (congrArg G (Order.succ_eq_add_one i)))
    have low : G i<a := cut i ((Order.lt_succ i).trans_eq S)
    refine ⟨i,⟨low,up⟩,?_⟩
    intro j J
    rcases lt_trichotomy j i with N|N|N
    · have C := G_normal.monotone (Order.add_one_le_of_lt N)
      exact False.elim (J.2.not_ge (C.trans low.le))
    · exact N
    · have C := G_normal.monotone (Order.add_one_le_of_lt N)
      exact False.elim (up.not_ge (C.trans J.1.le))
  · have H : G m≤a := by
      rw [G_normal.apply_of_isSuccLimit L]
      exact Ordinal.iSup_le fun i=>(cut i.1 i.2).le
    exact False.elim (Am.not_ge H)

theorem every_off_branch_native_cycle_has_a_unique_gap {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (S : OffBranch R a) :
    ∃! i, G i<a ∧ a<G (i+1) := by
  obtain ⟨B,E,M,Oa⟩ := S
  have aA := B.trans (firstChartBeyondCycle_spec hR).1.1
  have H : TailHost R a := ⟨aA,E,(grid_root_pure_limit_tail_gate hR aA E).1
    ((idx_power E).trans_le M.ge)⟩
  have G0 : G 0=phiOmega00 := by rw [G_eq_V]; rfl
  exact nonbranch_epsilon_in_unique_successor_gap E (B.trans_le (first_native_restart_le_point hR))
    (G0.trans_le ((ternary_is_least_native_tail hR).2 H)) Oa

theorem early_restart_forces_first_isolated_gap_between_successive_ordinary_hosts {R : Rows}
    (hR : presents (·≤2) false R) (H : FirstChartBeyondCycle R<point) :
    ∃ a i, IsLeast {b | OffBranch R b} a ∧
      G i<a ∧ a<G (i+1) ∧
      lhVal a=a^ω+a*(a*ω+1)+1 ∧ R 1 a (a^ω) ∧
      (∀ b,G i<b → b<a → IsEps b → muVal R b≠b^ω) := by
  obtain ⟨a,I,W,edge,_⟩ := early_restart_has_isolated_native_cycle_gap hR H
  obtain ⟨i,⟨L,U⟩,_⟩ := every_off_branch_native_cycle_has_a_unique_gap hR I.1
  refine ⟨a,i,I,L,U,W,edge,?_⟩
  intro b Ib Ba E M
  have P : b∈Set.range G := by
    by_contra S
    exact Ba.not_ge (I.2 ⟨Ba.trans I.1.1,E,M,S⟩)
  obtain ⟨j,rfl⟩ := P
  have J := G_normal.strictMono.lt_iff_lt.1 Ib
  exact (Ba.trans U).not_ge (G_normal.monotone (Order.add_one_le_of_lt J))

#print axioms every_off_branch_native_cycle_has_a_unique_gap
#print axioms early_restart_forces_first_isolated_gap_between_successive_ordinary_hosts
end
end LogicUnity.CrossRepo.DotWilkenBridgeOffBranchSuccessorGap
