import LogicUnity.CrossRepo.WilkenIntervalNative
import LogicUnity.CrossRepo.WilkenBridgeLimitForkOmegaSqGapMu

/-!
# The μ test in the second Veblen band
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

open DotWilkenBridgeFiniteVeblenUpper (forkBase native_mu_lt_power_below_forkBase)
open WilkenBridgeAllEpsBelowGamma0Walls (all_eps_below_gamma0_repaired_global_wall)
open WilkenBridgeFiniteVeblenNativeWalls (GapMuBound veblen_lt_forkBase_succ
  lt_veblen_of_lt_forkBase_succ finite_band_full_agreement_of_gapMu)
open private forkBase_lt_gamma0 from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls

theorem bracket (n : O) {t a : O} (L : veblen n 0 ≤ a) (U : a < veblen n t) :
    ∃ k, k + 1 ≤ t ∧ veblen n k ≤ a ∧ a < veblen n (k + 1) := by
  induction t using Ordinal.limitRecOn with
  | zero => exact (U.not_ge L).elim
  | add_one t ih =>
    rcases lt_or_ge a (veblen n t) with H|H
    · obtain ⟨k,h,q,s⟩ := ih H
      exact ⟨k,h.trans (lt_add_one _).le,q,s⟩
    exact ⟨_,le_rfl,H,U⟩
  | limit t V ih =>
    rw [(isNormal_veblen n).apply_of_isSuccLimit V,Ordinal.lt_iSup_iff] at U
    obtain ⟨⟨s,h⟩,m⟩ := U
    have st : s < t := h
    obtain ⟨k,r,q,u⟩ := ih _ st m
    exact ⟨k,r.trans st.le,q,u⟩

theorem below_three {t : O} (h : t < forkBase 2) : landmark t < forkBase 2 :=
  veblen_lt_forkBase_succ 1 h

theorem below_gamma {t : O} (h : t < forkBase 2) : landmark t < Γ₀ :=
  (below_three h).trans (forkBase_lt_gamma0 2)

theorem level_one {a : O} (ha : a < Γ₀) (ep : IsEps a)
    (N : a ∉ Set.range (veblen 2)) : muBase 1 a = ω := by
  obtain ⟨γ,_,p,t,H,M,_⟩ := all_eps_below_gamma0_repaired_global_wall ha ep
  have g : γ ≤ 1 := by
    apply le_of_not_gt
    intro h
    have G : (2 : O) ≤ γ := by simpa only [one_add_one_eq_two] using Order.add_one_le_of_lt h
    apply N
    rw [H]
    rcases G.eq_or_lt with rfl|l
    · exact ⟨_,rfl⟩
    exact ⟨_,veblen_veblen_of_lt l _⟩
  rw [M,g.antisymm (Order.one_le_iff_pos.2 p),opow_one]

/-- Below φ(3,0) a non-landmark epsilon has only two possible native
μ values, and the larger one would contradict the gap condition. -/
theorem omega_of_gap {R : Rows} (hR : presents (· ≤ 2) false R)
    {z a : O} (h : z ≤ forkBase 2) (G : GapMuBound R 1 z) (ha : a < z)
    (ep : IsEps a) (N : a ∉ Set.range (veblen 2)) : muVal R a = ω := by
  have B := ha.trans_le h
  have aA := (B.trans (forkBase_lt_gamma0 2)).trans RnGammaZero.gamma0_lt_canonicalAnswer
  obtain ⟨η,p,H⟩ := muVal_exists_opow hR aA ep
  have hη : η < (2 : O) + 1 := (opow_lt_opow_iff_right one_lt_omega0).1 (by
    rw [← H]
    exact native_mu_lt_power_below_forkBase hR ep 2 B)
  have l := (Order.lt_add_one_iff.1 hη).lt_of_ne (fun E => N (G _ ha ep (H.trans (by rw [E]; rfl))))
  have u : η ≤ 1 := Order.lt_add_one_iff.1 (by simpa only [one_add_one_eq_two] using l)
  rw [H,u.antisymm (Order.one_le_iff_pos.2 p),opow_one]

#print axioms bracket
#print axioms level_one
#print axioms omega_of_gap

end
end LogicUnity.CrossRepo.WilkenInterval
