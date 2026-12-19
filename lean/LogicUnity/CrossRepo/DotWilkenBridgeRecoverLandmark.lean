import LogicUnity.CrossRepo.DotWilkenBridgeRawTopComparison
import LogicUnity.CrossRepo.DotWilkenBridgeBeyondTernary

namespace LogicUnity.CrossRepo.DotWilkenBridgeRecoverLandmark
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonIncompressible DotWilkenHeight
open DotWilkenBridgePairedCofinality DotWilkenBridgeFirstHostFanSupremum
open DotWilkenBridgeRawTopComparison DotWilkenBridgeWilkenExactFanLandmarks
open HeightStopsTerminalCaps (nextEps nextEps_isEps nextEps_le_of_lt_eps lt_nextEps)
noncomputable section

theorem native_landmark_recovered_from_least_top {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    kIndex (carlsonTop R n)=nBase R n := by
  let a := nBase R n
  have M := minimum_fan_host hR (n+1)
  have E : IsEps a := M.1.1.2.1
  have aA : a<A := M.1.1.1
  have K : kappaVal R a=a :=
    HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR M.2.le E
  have B : a≤lhVal a := (native_top_bounds hR n).1
  apply (kIndex_eq_iff_mem_compI hR aA).2
  change kappaVal R a≤lhVal a ∧ lhVal a≤lhVal a
  rw [K]
  exact ⟨B,le_rfl⟩

theorem native_least_top_in_same_epsilon_interval {R : Rows} (hR : presents (·≤2) false R)
    (n : Nat) : carlsonTop R n<nextEps (nBase R n) := by
  let a := nBase R n
  let b := nextEps a
  have E : IsEps b := nextEps_isEps a
  have T := native_top_bounds hR n
  by_cases H : nativeChainIndex 1≤b
  · exact T.2.trans_le H
  · have L := lt_of_not_ge H
    have bA : b<A := L.trans (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR L.le E
    exact (lhVal_lt_kappaVal_of_lt hR (lt_nextEps a) bA).trans_eq K

/-- The arithmetic and native finite landmarks are intrinsic in the raw ordinal tops:
each is the greatest epsilon at or below its respective actual top. -/
theorem paired_landmarks_are_greatest_eps_below_tops {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    IsGreatest {x : O | IsEps x ∧ x≤carlsonTop R n} (nBase R n) ∧
    IsGreatest {x : O | IsEps x ∧ x≤wilkenTop n} (wBase n) := by
  have H := native_top_bounds hR n
  have W := wilken_top_bounds n
  refine ⟨⟨⟨(minimum_fan_host hR (n+1)).1.1.2.1,H.1⟩,?_⟩,
    ⟨⟨(wilken_first_exact_grid_fan_cut n).1.2.1,W.1⟩,?_⟩⟩
  · rintro x ⟨X,L⟩
    by_contra! N
    exact (native_least_top_in_same_epsilon_interval hR n).not_ge ((nextEps_le_of_lt_eps N X).trans L)
  · rintro x ⟨X,L⟩
    by_contra! N
    exact W.2.1.not_ge ((nextEps_le_of_lt_eps N X).trans L)

#print axioms native_landmark_recovered_from_least_top
#print axioms native_least_top_in_same_epsilon_interval
#print axioms paired_landmarks_are_greatest_eps_below_tops
end
end LogicUnity.CrossRepo.DotWilkenBridgeRecoverLandmark

