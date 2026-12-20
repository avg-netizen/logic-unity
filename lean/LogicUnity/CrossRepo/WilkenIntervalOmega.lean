import LogicUnity.CrossRepo.WilkenIntervalLandmark

/-!
# All finite levels and all intervening ordinals below φ(ω,0)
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
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open RnVeblenOmega (ForkPos ForkPos.lt ForkPos.rowTwo ForkPos.ex rowOne_refl
  opow_veblen_of_pos isSuccLimit_veblen_of_pos succ_lt_veblen_of_pos
  iterate_veblen_lt veblen_succ_split veblen_add_one_zero_eq_iSup)
open DotWilkenBridgeFiniteVeblenUpper (forkBase native_mu_lt_power_below_forkBase)
open WilkenBridgeNestedForkGapMu (Ex.and forkPos_at_exact_power_block_explicit forkPos_shift)

set_option maxHeartbeats 750000
open DotWilkenBridgeVeblenLower (native_mu_ge_veblen_below_A)
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local)
open WilkenBridgeFiniteVeblenNativeWalls (GapMuBound)
open private veblen_isEps_nat opow_nat_lt_veblen from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le cofinal_opow_dvd)
open DotWilkenBridgePowerTerminal (powerTail terminal_wall_power_bounds)
open DotWilkenBridgePowerCopy (power_tail_succ_of_cofinal_copy)
open private dvd_pos_le lhVal_succ_eq opow_logend_dvd from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls
open DotWilkenBridgeBelowGamma (last_veblen_level_of_eps_below_gamma wilken_mu_at_shifted_veblen)
open HeightThetaGammaZero (veblenShift)

abbrev firstLimit : O := veblen ω 0

theorem firstLimit_small : firstLimit < Γ₀ :=
  veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local.bot_lt

theorem proper_of_last {γ t : O} (N : veblen γ t ∉ Set.range (veblen (γ+1))) :
    t < veblen γ t := by
  refine ((isNormal_veblen γ).strictMono.id_le t).lt_of_ne ?_
  intro e
  apply N
  apply (mem_range_veblen (zero_le.trans_lt (lt_add_one γ)).ne').2
  intro j h
  rcases (Order.lt_add_one_iff.1 h).lt_or_eq with l|rfl
  · exact veblen_veblen_of_lt l _
  · rw [← e]; exact e.symm

theorem finite_description {a : O} (h : a < firstLimit) (ep : IsEps a) :
    ∃ (n : ℕ) (t : O), t < a ∧ veblen ((n+1:ℕ) : O) t = a ∧
      muBase 1 a = (ω : O)^((n+1:ℕ) : O) := by
  have ha := h.trans firstLimit_small
  obtain ⟨γ,gΓ,gp,s,E,N⟩ := last_veblen_level_of_eps_below_gamma ha ep
  have P := (proper_of_last (E ▸ N : veblen γ (veblenShift γ s) ∉
      Set.range (veblen (γ+1)))).trans_eq E
  have U := (wilken_mu_at_shifted_veblen gp gΓ (E.trans_lt ha))
  have g : γ < ω := by
    apply lt_of_not_ge
    intro l
    exact h.not_ge (((isNormal_veblen_zero.strictMono.monotone l).trans
      (veblen_le_veblen_iff_right.2 zero_le)).trans_eq E)
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 g
  cases n with
  | zero => simp at gp
  | succ n => exact ⟨n,_,P,E,by rw [← E]; exact U⟩

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

/-- Every ordinal up to the first limit of the finite bands
(excluding that limit) has a portable height witness at its own wall. -/
theorem realized_below {a : O} (h : a < firstLimit) : Realized R a := by
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    have L := h.trans firstLimit_small
    have G : ∀ z < a, Realized R z := fun _ p => ih _ p (p.trans h)
    by_cases E : IsEps a
    · obtain ⟨n,t,g,rfl,_⟩ := finite_description h E
      exact Earlier.realize hR ⟨g,L,G⟩
    exact realized_non_eps hR (L.trans RnGammaZero.gamma0_lt_canonicalAnswer) E G

/-- The gap hypothesis at all finite levels, simultaneously. -/
theorem all_gaps (n : ℕ) : GapMuBound R n firstLimit := by
  intro a h ep M
  obtain ⟨k,t,g,rfl,_⟩ := finite_description h ep
  have D : Earlier R k t :=
    ⟨g,h.trans firstLimit_small,fun _ p => realized_below hR (p.trans h)⟩
  have X := (isNormal_opow one_lt_omega0).strictMono.injective ((D.mu hR).symm.trans M)
  exact ⟨t,by rw [X]⟩

theorem mu_below {a : O} (h : a < firstLimit) (ep : IsEps a) :
    muVal R a = muBase 1 a := by
  obtain ⟨n,t,g,rfl,B⟩ := finite_description h ep
  rw [B]
  exact Earlier.mu hR ⟨g,h.trans firstLimit_small,fun _ l => realized_below hR (l.trans h)⟩

theorem comparison_below {a : O} (h : a < firstLimit) (ep : IsEps a) :
    kappaVal R a = fixedOps.kappa [] a ∧ muVal R a = muBase 1 a ∧
    ∀ j ≤ muVal R a, nuVal R a j = fixedOps.nu [a] j := by
  have B := all_eps_below_gamma0_bridge hR (h.trans firstLimit_small) ep
  have U := mu_below hR h ep
  exact ⟨B.1,U,fun j l => B.2.2.2.2.1 j (l.trans_eq U)⟩

#print axioms finite_description
#print axioms realized_below
#print axioms all_gaps
#print axioms mu_below
#print axioms comparison_below

end
end LogicUnity.CrossRepo.WilkenInterval
