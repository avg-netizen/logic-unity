import LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartWall
import LogicUnity.CrossRepo.DotWilkenBridgeNativeRestartGrid
import LogicUnity.CrossRepo.DotWilkenBridgeBeyondTernary

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartRawTest
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open DotWilkenBridgeSecondTowerTheta DotWilkenBridgeSecondTowerMu
open DotWilkenBridgeFirstRestartUpper DotWilkenBridgeFirstRestartWall DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeTernaryCutoffExact DotWilkenBridgeBeyondTernary
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeFullCommonNu
open Wilken2021W98RecursiveEmptyScopeKappa
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open AnswerCoreFirstChainThreshold RnTernaryVeblen
open HeightStopsTerminalCaps (nextEps nextEps_le_of_lt_eps)
noncomputable section
set_option maxHeartbeats 1800000

theorem first_native_restart_strictly_after_tau {R : Rows} (hR : presents (·≤2) false R) :
    phiOmega00<FirstChartBeyondCycle R := by
  let a := FirstChartBeyondCycle R
  obtain ⟨aA,E,T⟩ := (firstChartBeyondCycle_spec hR).1
  have K : phiOmega00≤a := by
    rw [←sup_positive_sections_exact]
    apply Ordinal.iSup_le
    intro n
    apply section_le_of_native_power hR aA E
    exact ((isNormal_opow one_lt_omega0).monotone
      (mul_le_mul_right (natCast_lt_omega0 (n+1)).le a)).trans T.le
  refine K.lt_of_ne ?_
  intro J
  have T' := T
  change (ω:O)^(a*ω)<muVal R a at T'
  have J' : a=phiOmega00 := J.symm
  rw [J',native_mu_matches_ternary_limit hR,DotWilkenBridgeTernaryLimit.ternary_limit_wilken_mu,
    opow_mul,omega0_opow_phiOmega00] at T'
  exact T'.false

theorem first_native_restart_at_least_epsilon_limit_after_tau {R : Rows}
    (hR : presents (·≤2) false R) :
    (⨆ n : Nat,afterTernary n)≤FirstChartBeyondCycle R := by
  let a := FirstChartBeyondCycle R
  obtain ⟨aA,E,T⟩ := (firstChartBeyondCycle_spec hR).1
  have qa : (ω:O)<muVal R a := by
    have AP := (one_lt_of_eps E).pos
    have ωa : (ω:O)≤a*ω := by simpa only [one_mul] using (mul_le_mul_left (one_lt_of_eps E).le (ω:O))
    have W : (1:O)<a*ω := one_lt_omega0.trans_le ωa
    rw [←opow_one (ω:O)]
    exact ((isNormal_opow one_lt_omega0).strictMono W).trans T
  have J (n : Nat) : afterTernary n<a := by
    induction n with
    | zero => exact first_native_restart_strictly_after_tau hR
    | succ n ih =>
      change nextEps (afterTernary n)<a
      refine (nextEps_le_of_lt_eps ih E).lt_of_ne ?_
      intro e
      have H := DotWilkenBridgeNativeMu.pureMu_eq_omega_at_nextEps hR (ih.trans aA)
      rw [e] at H
      exact qa.ne H.symm
  exact Ordinal.iSup_le fun n=>(J n).le

theorem first_restart_match_full {R : Rows} (hR : presents (·≤2) false R)
    (J : FirstChartBeyondCycle R=point) :
    kappaVal R point=fixedOps.kappa [] point ∧
      muVal R point=muBase 1 point ∧
      (∀ i≤muVal R point,nuVal R point i=fixedOps.nu [point] i) ∧
      lhVal point=(trackingPair [] point).total := by
  have aA : point<A := J ▸ (firstChartBeyondCycle_spec hR).1.1
  have K : kappaVal R point=point := J ▸ (firstChartBeyondCycle_is_native_wall hR).1
  have M : muVal R point=muBase 1 point := by
    have N : muVal R (FirstChartBeyondCycle R)=(ω:O)^(FirstChartBeyondCycle R*ω+1) :=
      (firstChartBeyondCycle_muVal_eq hR).1
    rw [J,opow_add_one,opow_mul,point_eps,←point_wilken_mu] at N
    exact N
  have L : lhVal point=point^ω*ω+point*(point*ω+2) := by
    have W := first_native_restart_wall_closed_form hR
    dsimp only at W
    rwa [J] at W
  refine ⟨K.trans (first_sector_epsilon_grid_identity point_eps point_lt_BHO.le).symm,M,?_,
    L.trans repaired_first_restart_wall_exact.symm⟩
  intro i I
  exact native_repaired_nu_entire_common_domain hR aA point_eps point_lt_BHO.le K
    i I (I.trans_eq M)

theorem native_five_point_top_le_repaired_first_restart {R : Rows} (hR : presents (·≤2) false R) :
    beyondCycleValue≤(trackingPair [] point).total ∧
      (beyondCycleValue=(trackingPair [] point).total ↔ FirstChartBeyondCycle R=point) := by
  let a := FirstChartBeyondCycle R
  have V : lhVal a=beyondCycleValue := (firstChartBeyondCycle_muVal_eq hR).2.1
  have isLt : a<point → beyondCycleValue < (trackingPair [] point).total := by
    intro L
    have h := firstChartBeyondCycle_lt_nativeChainIndex_one hR
    have pLe : point≤(trackingPair [] point).total := by
      rw [repaired_first_restart_wall_exact]
      exact ((show point≤point^ω from
        (show point=point^(1:O) from (opow_one _).symm).trans_le
          ((isNormal_opow (one_lt_of_eps point_eps)).monotone one_lt_omega0.le)).trans
          (Ordinal.le_mul_left _ omega0_pos)).trans le_self_add
    have W : beyondCycleValue<point := by
      by_cases J : point≤nativeChainIndex 1
      · have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR J point_eps
        exact V.symm.trans_lt ((lhVal_lt_kappaVal_of_lt hR L (J.trans_lt (nativeChainIndex_lt_A 1))).trans_eq K)
      · have K := (NativeMuFirstLevel.nativeChainIndex_one_data hR).1
        exact V.symm.trans_lt (((lhVal_lt_kappaVal_of_lt hR h (nativeChainIndex_lt_A 1)).trans_eq K).trans
          (lt_of_not_ge J))
    exact W.trans_le pLe
  have EQ (E : a=point) : beyondCycleValue=(trackingPair [] point).total := by
    have P := (first_restart_match_full hR E).2.2.2
    exact V.symm.trans ((congrArg lhVal E).trans P)
  refine ⟨(first_native_restart_le_point hR).lt_or_eq.elim (fun L=>(isLt L).le) (fun E=>(EQ E).le),
    ⟨?_,EQ⟩⟩
  intro L
  by_contra J
  exact (isLt ((first_native_restart_le_point hR).lt_of_ne J)).ne L

#print axioms first_native_restart_strictly_after_tau
#print axioms first_native_restart_at_least_epsilon_limit_after_tau
#print axioms first_restart_match_full
#print axioms native_five_point_top_le_repaired_first_restart
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartRawTest

