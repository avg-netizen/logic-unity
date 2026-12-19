import LogicUnity.CrossRepo.DotWilkenBridgeNativeTowerSaturation
import LogicUnity.CrossRepo.DotWilkenBridgeBHOArithmeticDonors

namespace LogicUnity.CrossRepo.DotWilkenBridgeBHOFirstHostDiagnostic
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeNativeTowerSaturation DotWilkenBridgeBHOArithmeticDonors
open DotWilkenBridgeEpsilonTowerEnvelope (tower)
open HeightStopsTernaryVeblen (kappa_fixed_of_eps_le_nativeChainIndex_one
  muVal_lt_nextEps_of_eps_lt_nativeChainIndex_one)
noncomputable section
set_option maxHeartbeats 1050000

abbrev BH : O := towerID 1

theorem BHO_eps : IsEps BH := by
  change IsEps (towerID 1)
  rw [towerID_eq_thetaSup]
  exact HeightTowerLocChains.isEps_thetaSup 1

/-- A late native first host would force an eventual *strict* deficit
along the same explicit nest that approaches BHO arithmetically.
The proof only uses the native rows, actual terminal-bar transfer, and
Wilken arithmetic below BHO. It makes no identification assumption. -/
theorem late_host_forces_eventual_native_deficits {R : Rows} (hR : presents (·≤2) false R)
    (H : BH<nativeChainIndex 1) :
    ∃ m : Nat, 3≤m ∧ ∀ k≥m, muVal R (donor k)<muBase 1 (donor k) := by
  have A' := H.trans (nativeChainIndex_lt_A 1)
  have E := BHO_eps
  have K := kappa_fixed_of_eps_le_nativeChainIndex_one hR H.le E
  have Low := muVal_lt_nextEps_of_eps_lt_nativeChainIndex_one hR H E
  have no : ¬TowerSupply R BH := fun S=>
    Low.not_ge (tower_supply_forces_next_epsilon hR A' E K S)
  unfold TowerSupply at no
  push_neg at no
  obtain ⟨n,z,Z,F⟩ := no
  obtain ⟨m,M,G⟩ := arithmetic_tower_eventually_above n Z
  refine ⟨m,M,?_⟩
  intro k L
  obtain ⟨Z',K',Keps,Kmu⟩ := G k L
  have Kκ := kappa_fixed_of_eps_le_nativeChainIndex_one hR (K'.trans H).le Keps
  exact (F (donor k) Z' K' Keps Kκ).trans_lt Kmu

theorem early_host_forces_native_excess {R : Rows} (hR : presents (·≤2) false R)
    (H : nativeChainIndex 1<BH) :
    muBase 1 (nativeChainIndex 1)<muVal R (nativeChainIndex 1) := by
  have E : IsEps (nativeChainIndex 1) :=
    (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1.2.1
  rw [(NativeMuFirstLevel.nativeChainIndex_one_data hR).2.1]
  exact HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E H

/-- To identify the native first host with BHO, it suffices that the
native μ never overshoot Wilken below BHO and that the explicit donor
nest agree cofinally in the weak lower direction. There is no
remaining comparison of relative or absolute finite charts in this
criterion. -/
theorem BHO_host_of_one_sided_bridge {R : Rows} (hR : presents (·≤2) false R)
    (upper : ∀ a<BH, IsEps a → muVal R a≤muBase 1 a)
    (cofinal_lower : ∀ m : Nat, ∃ k≥m, muBase 1 (donor k)≤muVal R (donor k)) :
    nativeChainIndex 1=BH := by
  rcases lt_trichotomy (nativeChainIndex 1) BH with H|H|H
  · have E : IsEps (nativeChainIndex 1) :=
      (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1.2.1
    exact False.elim ((early_host_forces_native_excess hR H).not_ge (upper _ H E))
  · exact H
  · obtain ⟨m,_,M⟩ := late_host_forces_eventual_native_deficits hR H
    obtain ⟨k,K,U⟩ := cofinal_lower m
    exact False.elim ((M k K).not_ge U)

theorem BHO_host_or_explicit_mismatch {R : Rows} (hR : presents (·≤2) false R) :
    nativeChainIndex 1=BH ∨
    (nativeChainIndex 1<BH ∧ muBase 1 (nativeChainIndex 1)<muVal R (nativeChainIndex 1)) ∨
    ∃ m : Nat, 3≤m ∧ ∀ k≥m, muVal R (donor k)<muBase 1 (donor k) := by
  rcases lt_trichotomy (nativeChainIndex 1) BH with H|H|H
  · exact Or.inr (Or.inl ⟨H,early_host_forces_native_excess hR H⟩)
  · exact Or.inl H
  · exact Or.inr (Or.inr (late_host_forces_eventual_native_deficits hR H))

#print axioms late_host_forces_eventual_native_deficits
#print axioms BHO_host_of_one_sided_bridge
#print axioms BHO_host_or_explicit_mismatch
end
end LogicUnity.CrossRepo.DotWilkenBridgeBHOFirstHostDiagnostic
