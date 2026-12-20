import LogicUnity.CrossRepo.WilkenBridgePhiTwoOmegaExactWalls

/-!
# Epsilon indices between consecutive binary Veblen landmarks

The finite-index lemmas of A-R2189 extend to arbitrary ordinal indices.
-/

namespace LogicUnity.CrossRepo.WilkenInterval

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1)
open DotWilkenHeight
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeAllEpsBelowGamma0Walls (all_eps_below_gamma0_bridge)
open WilkenLocation (ExactWall Agreement)

noncomputable section

open private veblen_isEps_of_ge_one from LogicUnity.CrossRepo.WilkenBridgePhiTwoOmegaExactWalls

abbrev landmark (k : O) : O := veblen 2 k

theorem landmark_mono : StrictMono landmark := veblen_right_strictMono 2

theorem landmark_epsilon_fixed (k : O) : ε_ (landmark k) = landmark k := by
  rw [← HeightThetaGammaZero.veblen_one_eq_epsilon]
  exact veblen_veblen_of_lt one_lt_two (k : O)

theorem landmark_isEps (k : O) : IsEps (landmark k) :=
  veblen_isEps_of_ge_one (show (1 : O) ≤ 2 by norm_num)

theorem eps_between_landmark {k : O} {ξ : O}
    (hlo : landmark k < ξ) (hhi : ξ < landmark (k + 1)) :
    landmark k < ε_ ξ ∧ ε_ ξ < landmark (k + 1) := by
  refine ⟨?_, ?_⟩
  · rw [← landmark_epsilon_fixed k, ← HeightThetaGammaZero.veblen_one_eq_epsilon,
      ← HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact veblen_right_strictMono 1 hlo
  · rw [← landmark_epsilon_fixed (k + 1), ← HeightThetaGammaZero.veblen_one_eq_epsilon,
      ← HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact veblen_right_strictMono 1 hhi

theorem lt_eps_of_between_landmark {k : O} {ξ : O}
    (hlo : landmark k < ξ) (hhi : ξ < landmark (k + 1)) : ξ < ε_ ξ := by
  have hle : ξ ≤ ε_ ξ := by
    rw [← HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact (veblen_right_strictMono 1).id_le ξ
  refine hle.lt_of_ne fun heq => ?_
  have hmem : ξ ∈ Set.range (deriv (veblen 1)) := by
    rw [mem_range_deriv (isNormal_veblen 1)]
    rw [← HeightThetaGammaZero.veblen_one_eq_epsilon] at heq
    exact heq.symm
  obtain ⟨δ, hδ⟩ := hmem
  have hveb2 : veblen 2 δ = ξ := by
    rw [show (2 : O) = 1 + 1 by norm_num, veblen_add_one]
    exact hδ
  have hδ_gt : k < δ :=
    (veblen_right_strictMono 2).lt_iff_lt.1 (hveb2.symm ▸ hlo)
  have hδ_lt : δ < (k + 1) :=
    (veblen_right_strictMono 2).lt_iff_lt.1 (hveb2.symm ▸ hhi)
  have hle' : (k + 1) ≤ δ := by
    exact Order.add_one_le_of_lt hδ_gt
  exact hδ_lt.not_ge hle'

theorem exists_index_between_landmark {k : O} {a : O}
    (hlo : landmark k < a) (hhi : a < landmark (k + 1)) (ep : IsEps a) :
    ∃ ξ : O, landmark k < ξ ∧ ξ < landmark (k + 1) ∧ ε_ ξ = a := by
  have hm : a ∈ Set.range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro b hb
    have eb : b = 0 := Order.lt_one_iff.mp hb
    subst b
    simpa [veblen_zero] using (show (ω : O) ^ a = a from ep)
  obtain ⟨ξ, hξ⟩ := hm
  rw [HeightThetaGammaZero.veblen_one_eq_epsilon] at hξ
  refine ⟨ξ, ?_, ?_, hξ⟩
  · have h : ε_ (landmark k) < ε_ ξ := by rw [landmark_epsilon_fixed, hξ]; exact hlo
    rw [← HeightThetaGammaZero.veblen_one_eq_epsilon, ← HeightThetaGammaZero.veblen_one_eq_epsilon] at h
    exact (veblen_right_strictMono 1).lt_iff_lt.1 h
  · have h : ε_ ξ < ε_ (landmark (k + 1)) := by rw [landmark_epsilon_fixed, hξ]; exact hhi
    rw [← HeightThetaGammaZero.veblen_one_eq_epsilon, ← HeightThetaGammaZero.veblen_one_eq_epsilon] at h
    exact (veblen_right_strictMono 1).lt_iff_lt.1 h

theorem not_mem_range_veblen_two_of_between {k : O} {a : O}
    (hlo : landmark k < a) (hhi : a < landmark (k + 1)) :
    a ∉ Set.range (veblen 2) := by
  rintro ⟨δ, rfl⟩
  have hgt : k < δ := (veblen_right_strictMono 2).lt_iff_lt.1 hlo
  have hlt : δ < (k + 1) := (veblen_right_strictMono 2).lt_iff_lt.1 hhi
  exact hlt.not_ge (Order.add_one_le_of_lt hgt)

/-- Only the native values inside the current open interval enter
the recursion. The earlier landmark can have an arbitrary tail. -/
def OmegaGap (R : Rows) (k : O) : Prop :=
  ∀ a, landmark k < a → a < landmark (k + 1) → IsEps a → muVal R a = ω

theorem OmegaGap.data {R : Rows} (hR : presents (· ≤ 2) false R) {k a : O}
    (upper : landmark (k + 1) < Γ₀) (G : OmegaGap R k)
    (lo : landmark k < a) (hi : a < landmark (k + 1)) (ep : IsEps a) :
    kappaVal R a = fixedOps.kappa [] a ∧ fixedOps.kappa [] a = a ∧ muVal R a = ω := by
  have H := all_eps_below_gamma0_bridge hR (hi.trans upper) ep
  exact ⟨H.1,H.2.1,G a lo hi ep⟩

#print axioms exists_index_between_landmark
#print axioms not_mem_range_veblen_two_of_between
#print axioms OmegaGap.data

end
end LogicUnity.CrossRepo.WilkenInterval
