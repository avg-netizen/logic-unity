import LogicUnity.CrossRepo.DotWilkenBridgeRecoverLandmark

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitLandmarks
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgePairedCofinality DotWilkenBridgeFirstHostFanSupremum
open DotWilkenBridgePairedFanLandmarks DotWilkenBridgeExactRelativeGridFan
open DotWilkenBridgeRawTopComparison DotWilkenBridgeCarlsonPureFan
open DotWilkenBridgeEpsilonGridIdentity
open RnTernaryVeblen (P)
open HeightStopsTerminalCaps (nextEps nextEps_isEps nextEps_le_of_lt_eps)
noncomputable section

private theorem omega_lt_fanCut {a : O} (E : IsEps a) (n : Nat) : (ω:O)<fanCut a n := by
  unfold fanCut
  nth_rw 1 [←opow_one (ω:O)]
  apply (isNormal_opow one_lt_omega0).strictMono
  exact (one_le_iff_pos.2 (opow_pos (rootPower a n) omega0_pos)).trans_lt (lt_add_one _)

theorem native_epsilon_bases_closed_below_landmarks {R : Rows} (hR : presents (·≤2) false R)
    (n : Nat) {x : O} (X : x<nBase R n) : nextEps x<nBase R n := by
  let a := nBase R n
  have M := minimum_fan_host hR (n+1)
  have E : IsEps a := M.1.1.2.1
  have aA : a<A := M.1.1.1
  have N : muVal R a=fanCut a n := (native_fan_minimum_cut_and_wall hR n).1
  refine (nextEps_le_of_lt_eps X E).lt_of_ne ?_
  intro J
  have J' : nextEps x=a := J
  have W := DotWilkenBridgeNativeMu.pureMu_eq_omega_at_nextEps hR (X.trans aA)
  rw [J',N] at W
  exact (omega_lt_fanCut E n).ne W.symm

theorem wilken_epsilon_bases_closed_below_landmarks (n : Nat) {x : O}
    (X : x<wBase n) : nextEps x<wBase n := by
  let b := wBase n
  have E : IsEps b := (DotWilkenBridgeWilkenExactFanLandmarks.wilken_first_exact_grid_fan_cut n).1.2.1
  have bI : b < infOp 1 := eps_first_sector_bho_inf (wBase_lt_host n).le
  have N : muBase 1 b=fanCut b n := DotWilkenBridgeWilkenExactFanLandmarks.wilken_fan_threshold_at_donor n
  refine (nextEps_le_of_lt_eps X E).lt_of_ne ?_
  intro J
  have J' : nextEps x=b := J
  have W := DotWilkenBridgeArithmetic.muBase_one_nextEps (X.trans bI)
  rw [J',N] at W
  exact (omega_lt_fanCut E n).ne W.symm

theorem first_native_host_is_least_bound_for_all_Carlson_P {R : Rows}
    (hR : presents (·≤2) false R) :
    IsLeast {u : O | ∀ n,∃ v d : O,d<u ∧ P R (n+1) v d} (nativeChainIndex 1) := by
  refine ⟨?_,?_⟩
  · intro n
    obtain ⟨v,W⟩ := (Carlson_P_exact_least_top hR n).1
    exact ⟨v,_,(native_top_bounds hR n).2,W⟩
  · intro u H
    rw [←native_host_is_sup_Carlson_tops hR]
    apply Ordinal.iSup_le
    intro n
    obtain ⟨v,d,D,W⟩ := H n
    exact (((Carlson_P_exact_least_top hR n).2 ⟨v,W⟩).trans_lt D).le

#print axioms native_epsilon_bases_closed_below_landmarks
#print axioms wilken_epsilon_bases_closed_below_landmarks
#print axioms first_native_host_is_least_bound_for_all_Carlson_P
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitLandmarks

