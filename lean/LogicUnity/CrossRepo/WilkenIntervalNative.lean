import LogicUnity.CrossRepo.WilkenIntervalLower
import LogicUnity.CrossRepo.WilkenIntervalReflect
import LogicUnity.CrossRepo.WilkenIntervalRepaired

/-!
# Exact native recursion from the local μ law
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

open HeightStopsTerminalCaps (nextEps)
open WilkenBridgeSuccEpsAndE4Walls (nextEps_full_repaired_comparison)
open WilkenBridgeFirstBandNativeWalls (logend_lt_of_between_lastSplit)
open private eps_succ_eq_nextEps_local gamma0_lt_towerID_one_local
  from LogicUnity.CrossRepo.WilkenBridgePhiTwoOmegaExactWalls

set_option maxHeartbeats 750000

/-- The native recursion depends on the μ values in the open
interval alone. No wall or μ formula at the left endpoint is used. -/
theorem OmegaGap.native {R : Rows} (hR : presents (· ≤ 2) false R)
    {k : O} (upper : landmark (k + 1) < Γ₀) (G : OmegaGap R k) :
    ∀ ξ : O, landmark k < ξ → ξ < landmark (k + 1) →
      lhVal (ε_ ξ) = ε_ ξ * (ω + 1) + lhVal (logend ξ) := by
  intro ξ
  induction ξ using Ordinal.lt_wf.induction with
  | h ξ ih =>
    intro hlo hhi
    apply le_antisymm _ (G.lower hR upper hlo hhi)
    have ⟨ea_lo, ea_hi⟩ := eps_between_landmark hlo hhi
    have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
    have aa : ε_ ξ < A := ea_hi.trans (upper.trans RnGammaZero.gamma0_lt_canonicalAnswer)
    have hsec := G.data hR upper ea_lo ea_hi ep
    have μa : muVal R (ε_ ξ) = ω := hsec.2.2
    have hξ0 : ξ ≠ 0 := ((one_lt_of_eps (landmark_isEps k)).pos.trans hlo).ne'
    -- Case 1: `logend ξ = 0` (`ξ` is a successor)
    by_cases hz0 : logend ξ = 0
    · rw [hz0, lhVal_zero, add_zero]
      have h1 : (lastSplit ξ).2 = 1 :=
        (logend_eq_zero_iff.1 hz0).resolve_left hξ0
      have hsp := lastSplit_spec hξ0
      let ξ_pre := (lastSplit ξ).1
      have hξ_succ : ξ = ξ_pre + 1 := by
        change ξ = (lastSplit ξ).1 + 1; rw [← h1]; exact hsp.1
      have heq : ε_ ξ = nextEps (ε_ ξ_pre) := by
        rw [hξ_succ, eps_succ_eq_nextEps_local]
      have hpre_lt : ξ_pre < landmark (k + 1) := (hξ_succ ▸ lt_add_one ξ_pre).trans hhi
      have hcH : ε_ ξ_pre < towerID 1 :=
        (((veblen_right_strictMono 1) hpre_lt).trans_eq (landmark_epsilon_fixed (k + 1))).trans
          (upper.trans gamma0_lt_towerID_one_local)
      have hcmp := nextEps_full_repaired_comparison hR hcH
      have hwall : lhVal (ε_ ξ) = (trackingPair [] (ε_ ξ)).total := by
        rw [heq]; exact hcmp.2.2.2.2.2.1
      have hrep := (repaired upper hlo hhi).2
      rw [hz0] at hrep
      have hz : (trackingPair [] 0).total = 0 := by
        have h := WilkenLocation.zero_wall
        unfold ExactWall at h
        rw [lhVal_zero] at h
        exact h.symm
      rw [hwall, hrep, hz, add_zero]
    -- Case 2: `0 < z := logend ξ`
    have hzp : 0 < logend ξ := pos_iff_ne_zero.2 hz0
    let z := logend ξ
    let η₀ := max (lastSplit ξ).1 (landmark k)
    have hsp := lastSplit_spec hξ0
    have hξ_split : ξ = (lastSplit ξ).1 + (ω : O) ^ z := by
      change ξ = (lastSplit ξ).1 + (ω : O) ^ logend ξ
      rw [opow_logend hξ0]
      exact hsp.1
    have hlast_lt : (lastSplit ξ).1 < ξ := by
      conv_rhs => rw [hξ_split]
      exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    have hη₀_lt : η₀ < ξ := max_lt hlast_lt hlo
    have hη₀_ge_pk : landmark k ≤ η₀ := le_max_right _ _
    apply le_of_not_gt
    intro excess
    obtain ⟨b,hb,hba,eb,B⟩ := reflect_overrun hR (ea_hi.trans upper) ep μa
      (show ε_ η₀ < ε_ ξ from veblen_right_strictMono 1 hη₀_lt)
      hzp ((logend_le_self ξ).trans_lt (lt_eps_of_between_landmark hlo hhi)) excess
    have L : landmark k < b :=
      (landmark_epsilon_fixed k).symm.trans_lt
        (((veblen_right_strictMono 1).monotone hη₀_ge_pk).trans_lt hb)
    have U := hba.trans ea_hi
    obtain ⟨γ,hγlo,hγhi,rfl⟩ := exists_index_between_landmark L U eb
    have γξ := (veblen_right_strictMono 1).lt_iff_lt.1 hba
    have ηγ := (veblen_right_strictMono 1).lt_iff_lt.1 hb
    have strict := logend_lt_of_between_lastSplit hξ0
      ((le_max_left _ _).trans_lt ηγ) γξ
    have zA := ((logend_le_self ξ).trans_lt (lt_eps_of_between_landmark hlo hhi)).trans aa
    have step := (lhVal_lt_kappaVal_of_lt hR strict zA).trans_le (kappaVal_le_lhVal hR zA)
    have ge := B (G _ L U eb)
    rw [ih γ γξ hγlo hγhi] at ge
    exact step.not_ge ((add_le_add_iff_left _).1 ge)

theorem OmegaGap.exact_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {k ξ : O} (upper : landmark (k + 1) < Γ₀) (G : OmegaGap R k)
    (lo : landmark k < ξ) (hi : ξ < landmark (k + 1)) :
    ExactWall (ε_ ξ) ↔ ExactWall (logend ξ) := by
  unfold ExactWall
  rw [G.native hR upper ξ lo hi, (repaired upper lo hi).2, add_right_inj]

#print axioms OmegaGap.native
#print axioms OmegaGap.exact_iff

end
end LogicUnity.CrossRepo.WilkenInterval
