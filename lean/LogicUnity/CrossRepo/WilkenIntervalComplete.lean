import LogicUnity.CrossRepo.WilkenIntervalBracket

/-!
# Full agreement on closed intervals through the ω² landmark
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
open WilkenBridgeFirstBandNativeWalls (below_phi_two_unconditional)
open WilkenBridgeNonEpsWallReduction (all_walls_below_gamma0_iff_limit_eps)
open HeightThetaGammaZero (isSuccLimit_gamma0_local)
open WilkenBridgeLimitForkOmegaSqGapMu (gapMuBound_at_veblen_omega_sq)
open private omega_sq_lt_forkBase_succ from LogicUnity.CrossRepo.WilkenBridgeLimitForkOmegaSqGapMu

def CompleteThrough (R : Rows) (z : O) :=
  ∀ x ≤ z, kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x ∧ (IsEps x → Agreement R x)

variable {R : Rows} (hR : presents (· ≤ 2) false R)
variable {t : O} (ht : t < forkBase 2) (G : GapMuBound R 1 (landmark t))
include hR ht G

theorem interval_walls :
    ∀ x ≤ landmark t, kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x := by
  intro x
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    intro hx
    have xΓ := hx.trans_lt (below_gamma ht)
    have x₁ : x + 1 ≤ Γ₀ := Order.add_one_le_of_lt xΓ
    refine (all_walls_below_gamma0_iff_limit_eps hR x₁).2
      (fun a ha ep _ => ?_) x (lt_add_one x)
    have ax := Order.lt_add_one_iff.1 ha
    have at' := ax.trans hx
    by_cases F : a ∈ Set.range (veblen 2)
    · obtain ⟨s,rfl⟩ := F
      have st := landmark_mono.le_iff_le.1 at'
      have s₃ := st.trans_lt ht
      have ls : logend s < x :=
        ((logend_le_self s).trans_lt (lt_veblen_of_lt_forkBase_succ 1 s₃)).trans_le ax
      have V := finite_band_full_agreement_of_gapMu hR 1 s₃
        (fun b h => G b (h.trans_le at')) (ih _ ls (ls.le.trans hx)).2
      exact V.2.2.2.1
    rcases lt_or_ge a (landmark 0) with L|L
    · exact (below_phi_two_unconditional hR a L).2
    have ta := at'.lt_of_ne (fun e => F ⟨_,e.symm⟩)
    obtain ⟨k,ku,kl,kh⟩ := bracket 2 L ta
    have lo := kl.lt_of_ne (fun e => F ⟨_,e⟩)
    obtain ⟨ξ,l,h,rfl⟩ := exists_index_between_landmark lo kh ep
    have O' : OmegaGap R k := fun b g v e =>
      omega_of_gap hR (below_three ht).le G (v.trans_le (landmark_mono.monotone ku)) e
        (not_mem_range_veblen_two_of_between g v)
    have j := ((logend_le_self ξ).trans_lt (lt_eps_of_between_landmark l h)).trans_le ax
    exact (O'.exact_iff hR (below_gamma (ku.trans_lt ht)) l h).2 (ih _ j (j.le.trans hx)).2

theorem interval_complete : CompleteThrough R (landmark t) := by
  have W := interval_walls hR ht G
  intro a ha
  refine ⟨(W _ ha).1,(W _ ha).2,?_⟩
  intro ep
  by_cases F : a ∈ Set.range (veblen 2)
  · obtain ⟨s,rfl⟩ := F
    have s₃ := (landmark_mono.le_iff_le.1 ha).trans_lt ht
    have H := W _ (((logend_le_self s).trans_lt (lt_veblen_of_lt_forkBase_succ 1 s₃)).le.trans ha)
    exact (finite_band_full_agreement_of_gapMu hR 1 s₃
      (fun b h => G b (h.trans_le ha)) H.2).2.2.2.2.2
  have aΓ := ha.trans_lt (below_gamma ht)
  have M := omega_of_gap hR (below_three ht).le G (ha.lt_of_ne fun e => F ⟨_,e.symm⟩) ep F
  have E := M.trans (level_one aΓ ep F).symm
  have V := all_eps_below_gamma0_bridge hR aΓ ep
  exact ⟨V.1,E,fun i h => V.2.2.2.2.1 i (E ▸ h),(W _ ha).2⟩

omit G in
theorem interval_iff : CompleteThrough R (landmark t) ↔ GapMuBound R 1 (landmark t) := by
  refine ⟨?_,interval_complete hR ht⟩
  intro H b hb ep mb
  by_contra F
  have M := (H b hb.le).2.2 ep
  have B := M.2.1.trans (level_one (hb.trans (below_gamma ht)) ep F)
  have less : (ω : O) < (ω : O) ^ (2 : O) :=
    (opow_one (ω : O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 one_lt_two)
  exact less.ne (B.symm.trans mb)

omit ht G in
/-- The closed interval, including the endpoint and all non-principals. -/
theorem through_omega_sq : CompleteThrough R (veblen 2 ((ω : O) ^ (2 : O))) :=
  interval_complete hR (omega_sq_lt_forkBase_succ 1)
    (gapMuBound_at_veblen_omega_sq hR 1 le_rfl)

#print axioms interval_walls
#print axioms interval_complete
#print axioms interval_iff
#print axioms through_omega_sq

end
end LogicUnity.CrossRepo.WilkenInterval
