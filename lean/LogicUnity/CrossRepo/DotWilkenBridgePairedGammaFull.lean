import LogicUnity.CrossRepo.DotWilkenBridgePairedWall
import LogicUnity.CrossRepo.DotWilkenBridgePairedGammaFan

namespace LogicUnity.CrossRepo.DotWilkenBridgePairedGammaFull
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeFirstHostFanSupremum
open DotWilkenBridgePairedFanLandmarks DotWilkenBridgeWilkenExactFanLandmarks
open DotWilkenBridgePairedWall DotWilkenBridgePairedGammaFan DotWilkenBridgeBHOArithmeticDonors
open Wilken2021W98RecursiveEmptyScopeKappa
noncomputable section

theorem matched_landmark_full_comparison {R : Rows} (hR : presents (·≤2) false R)
    (n : Nat) (J : fanIndex R (n+1)=donor (n+2)) :
    let b := donor (n+2)
    kappaVal R b=fixedOps.kappa [] b ∧
    muVal R b=muBase 1 b ∧
    (∀ ξ≤muVal R b,nuVal R b ξ=fixedOps.nu [b] ξ) ∧
    lhVal b=(trackingPair [] b).total := by
  let b := donor (n+2)
  let a := fanIndex R (n+1)
  have J' : a=b := J
  obtain ⟨M,H⟩ := minimum_fan_host hR (n+1)
  have aA : a<A := M.1.1
  have bA : b<A := J' ▸ aA
  have E : IsEps b := (wilken_first_exact_grid_fan_cut n).1.2.1
  have bh : b≤nativeChainIndex 1 := J' ▸ H.le
  have H' : b≤towerID 1 := (donor_lt_BHO _).le
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bh E
  have m : muVal R a=fanCut a n := (native_fan_minimum_cut_and_wall hR n).1
  have m' : muVal R b=fanCut b n := J' ▸ m
  have N := m'.trans (show muBase 1 b=fanCut b n from wilken_fan_threshold_at_donor n).symm
  refine ⟨K.trans (first_sector_epsilon_grid_identity E H').symm,N,?_,matched_landmark_full_wall hR n J⟩
  intro i hi
  exact DotWilkenBridgeFullCommonNu.native_repaired_nu_entire_common_domain hR bA E H' K i hi (hi.trans_eq N)

theorem gamma_full_comparison {R : Rows} (hR : presents (·≤2) false R) :
    let b : O := Γ₀
    kappaVal R b=fixedOps.kappa [] b ∧
    muVal R b=muBase 1 b ∧
    (∀ ξ≤muVal R b,nuVal R b ξ=fixedOps.nu [b] ξ) ∧
    lhVal b=(trackingPair [] b).total := by
  have J : fanIndex R (0+1)=donor (0+2) :=
    (first_paired_native_base_is_gamma hR).trans first_paired_arithmetic_base_is_gamma.symm
  have M := matched_landmark_full_comparison hR 0 J
  dsimp only at M
  rwa [first_paired_arithmetic_base_is_gamma] at M

#print axioms matched_landmark_full_comparison
#print axioms gamma_full_comparison
end
end LogicUnity.CrossRepo.DotWilkenBridgePairedGammaFull

