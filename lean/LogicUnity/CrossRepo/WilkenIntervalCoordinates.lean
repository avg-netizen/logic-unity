import LogicUnity.CrossRepo.WilkenIntervalGammaStep

/-!
# Proper coordinates outside a normal diagonal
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

open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo lt_add_cases)
open RnVeblenOmega (rowOne_refl)
open WilkenBridgeNestedForkGapMu (Ex.and)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local
  lt_veblen_zero_of_lt_gamma0)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_le_self lastExp_zero)

set_option maxHeartbeats 900000
open HeightStopsTernaryVeblen (kappa_fixed_of_eps_le_nativeChainIndex_one)
open DotWilkenBridgeGammaRooms (gamma_epsilon gamma_admits_first_omega_phase)
open DotWilkenBridgeHigherPhaseBar (phase)
open DotWilkenBridgeArbitraryPhaseRooms (crest Room wall_of_room room_of_wall
  higher_room_succ_of_cofinal zero_room phase_crest_gate_exact)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le cofinal_opow_dvd)
open WilkenBridgeFirstBandNativeWalls (opow_logend_dvd)
open private dvd_pos_le lhVal_succ_eq from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls

variable {a : O} {f : O → O}

/-- Choose the last level of the normal hierarchy containing a,
with both coordinates strictly smaller. -/
theorem last_level (N : IsNormal f) (p : 0 < f 0) (m : a ∈ Set.range f)
    (d : veblenWith f a 0 ≠ a) :
    ∃ γ < a, ∃ t < a, veblenWith f γ t = a := by
  have no : a ∉ Set.range (veblenWith f a) := by
    rintro ⟨t,e⟩
    have h := (isNormal_veblenWith N a).monotone (zero_le : 0 ≤ t)
    exact d ((h.trans_eq e).antisymm ((veblenWith_zero_strictMono N p).id_le a))
  have step : ∀ δ ≤ a, a ∉ Set.range (veblenWith f δ) →
      ∃ γ < δ, a ∈ Set.range (veblenWith f γ) ∧ a ∉ Set.range (veblenWith f (γ+1)) := by
    intro δ
    induction δ using Ordinal.limitRecOn with
    | zero =>
      intro _ h
      rw [veblenWith_zero] at h
      exact (h m).elim
    | add_one δ ih =>
      intro h u
      by_cases H : a ∈ Set.range (veblenWith f δ)
      · exact ⟨δ,lt_add_one δ,H,u⟩
      obtain ⟨γ,q,Q⟩ := ih ((lt_add_one δ).le.trans h) H
      exact ⟨γ,q.trans (lt_add_one δ),Q⟩
    | limit δ L ih =>
      intro h u
      by_contra! B
      apply u
      apply (mem_range_veblenWith N L.ne_bot).2
      intro j l
      have g := L.add_one_lt l
      have V : a ∈ Set.range (veblenWith f (j+1)) := by
        by_contra H
        obtain ⟨γ,q,M,J⟩ := ih _ g (g.le.trans h) H
        exact J (B γ (q.trans g) M)
      exact (mem_range_veblenWith N (zero_le.trans_lt (lt_add_one j)).ne').1 V j (lt_add_one j)
  obtain ⟨γ,u,⟨t,e⟩,H⟩ := step a le_rfl no
  refine ⟨γ,u,t,((right_le_veblenWith N γ t).trans_eq e).lt_of_ne ?_,e⟩
  intro Y
  apply H
  apply (mem_range_veblenWith N (zero_le.trans_lt (lt_add_one γ)).ne').2
  intro j l
  rcases (Order.lt_add_one_iff.1 l).lt_or_eq with g|rfl
  · rw [← e,veblenWith_veblenWith_of_lt N g]
  · rwa [Y] at e

theorem binary_coordinates (E : IsEps a) (M : a ∉ Set.range Ordinal.gamma) :
    ∃ γ < a, 0 < γ ∧ ∃ t < a, veblen γ t = a := by
  have W : veblen a 0 ≠ a := fun g => M (mem_range_gamma.2 g)
  obtain ⟨γ,g,t,l,e⟩ := last_level (isNormal_opow one_lt_omega0)
    (by simpa only [opow_zero] using (one_pos : (0:O) < 1)) ⟨a,E⟩ W
  change veblen γ t = a at e
  refine ⟨γ,g,?_,t,l,e⟩
  by_contra! q
  rw [nonpos_iff_eq_zero.1 q,veblen_zero_apply] at e
  exact ((isNormal_opow one_lt_omega0).strictMono l).ne (e.trans E.symm)

abbrev firstGammaFixed : O := deriv Ordinal.gamma 0

theorem firstGammaFixed_le : firstGammaFixed ≤ nativeChainIndex 1 := by
  obtain ⟨i,e⟩ := (mem_range_deriv isNormal_gamma).2
    DotWilkenBridgeGammaRooms.ternary_limit_fixed_gamma
  exact (((isNormal_deriv Ordinal.gamma).monotone (zero_le : 0 ≤ i)).trans_eq e).trans
    RnTernaryVeblen.phiOmega00_le_valueIndex_chain2

theorem proper_gamma_index {i : O} (s : Ordinal.gamma i < firstGammaFixed) :
    i < Ordinal.gamma i := by
  refine (strictMono_gamma.id_le i).lt_of_ne ?_
  intro e
  obtain ⟨j,h⟩ := (mem_range_deriv isNormal_gamma).2 e.symm
  exact s.not_ge (((isNormal_deriv Ordinal.gamma).monotone (zero_le : 0 ≤ j)).trans_eq
    (h.trans e))

#print axioms last_level
#print axioms binary_coordinates
#print axioms firstGammaFixed_le
#print axioms proper_gamma_index

end
end LogicUnity.CrossRepo.WilkenInterval
