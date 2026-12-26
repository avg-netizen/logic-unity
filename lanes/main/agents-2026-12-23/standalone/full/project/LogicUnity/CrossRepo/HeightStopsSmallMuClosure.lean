-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightStopsSmallMuClosure; 57 of 807 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
import LogicUnity.CrossRepo.DotWilkenBridgeVeblenCofinality
import LogicUnity.CrossRepo.NativeMuFirstLevelFinal

/-! # HeightStopsSmallMuClosure

4 of the 30 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightStopsSmallMuClosure:
`gamma0_lt_nativeChainIndex_one`.
-/

namespace LogicUnity.CrossRepo.HeightStopsSmallMuClosure

open Classical Ordinal OriginalProblems.Patterns Set Wilken2021

open Order (IsSuccLimit)

open scoped Ordinal

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)

open LogicUnity.CrossRepo.DotWilkenHeight (towerID nativeChainIndex nativeChainIndex_lt_A)

open LogicUnity.CrossRepo.RnKappaIndex (Min1)

open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal lhVal kappaVal_spec kappaVal_lt_coreBound kappaVal_strictMono lhVal_lt_kappaVal_of_lt kappaVal_le_lhVal le_kappaVal lhVal_lt_coreBound)

open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)

open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)

open LogicUnity.CrossRepo.RoadmapHeight (Stops)

open LogicUnity.CrossRepo.HeightCoreThetaDichotomy (min1_iff_openWall stops_iff_min1_of_isSuccLimit stops_of_min1_of_isSuccLimit)

open LogicUnity.CrossRepo.HeightStopsTerminalCaps (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps lhVal_closed_iff_terminalCapClosed stops_and_walls_of_terminalCapClosed_le)

open LogicUnity.CrossRepo.DotWilkenBridgeCofinalDonors (small_mu_eventually_bounds_earlier_mu gamma0_mu_match_of_cofinal_smaller_mu)

open LogicUnity.CrossRepo.DotWilkenBridgeVeblenCofinality (cofinal_native_mu_below_gamma0)

open LogicUnity.CrossRepo.NativeMuFirstLevel (nativeChainIndex_one_isLeast_mu)

open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)

section SmallMuNextEps

private theorem eps_isPrincipal_mul {E : O} (hE : (ω : O) ^ E = E) :
    IsPrincipal (· * ·) E := by
  have hEE : (ω : O) ^ ((ω : O) ^ E) = E := by rw [hE, hE]
  exact hEE ▸ Ordinal.isPrincipal_mul_omega0_opow_opow E

end SmallMuNextEps

section SelfExceedingDichotomyAndLandmarks

private theorem nextEps_zero_eq_eps0 : nextEps (0 : O) = ε_ (0 : O) := by
  have h0ep : (ω : O) ^ (ε_ (0 : O)) = ε_ (0 : O) := Ordinal.omega0_opow_epsilon 0
  have h0pos : (0 : O) < ε_ (0 : O) := zero_lt_one.trans (admissible_epsilon h0ep).1
  apply le_antisymm
  · exact nextEps_le_of_lt_eps h0pos h0ep
  · change Ordinal.veblen 1 0 ≤ nextEps 0
    rw [show (1 : O) = 0 + 1 by simp, Ordinal.veblen_add_one, Ordinal.deriv_zero_right]
    exact Ordinal.nfp_le_fp (Ordinal.isNormal_veblen 0).monotone zero_le
      (by simpa [Ordinal.veblen_zero] using (nextEps_isEps 0).le)

private theorem eps0_lt_gamma0 {R : Rows} (hR : presents (· ≤ 2) false R) :
    (ε_ (0 : O) : O) < (Γ₀ : O) := by
  have hG_ep : (ω : O) ^ (Γ₀ : O) = (Γ₀ : O) := RnGammaZero.omega0_opow_gamma0
  have hG_pos : (0 : O) < (Γ₀ : O) := zero_lt_one.trans (admissible_epsilon hG_ep).1
  have hle : (ε_ (0 : O) : O) ≤ (Γ₀ : O) := by
    rw [← nextEps_zero_eq_eps0]
    exact nextEps_le_of_lt_eps hG_pos hG_ep
  refine hle.lt_of_ne fun heq => ?_
  have hG_mu : muVal R (Γ₀ : O) = (Γ₀ : O) * ω := by
    have hmatch := gamma0_mu_match_of_cofinal_smaller_mu hR (cofinal_native_mu_below_gamma0 hR)
    rw [hmatch, Wilken2021.muBase, Wilken2021.baseΩ_one, DotWilkenHeightGammaMu.gamma0_wilken_mu]
  have h0_mu : muVal R (ε_ (0 : O)) = ω := by
    rw [← nextEps_zero_eq_eps0]
    have h0A : (0 : O) < A :=
      zero_lt_one.trans ((admissible_epsilon hG_ep).1.trans RnGammaZero.gamma0_lt_canonicalAnswer)
    exact DotWilkenBridgeNativeMu.pureMu_eq_omega_at_nextEps hR h0A
  rw [heq, hG_mu] at h0_mu
  have hωlt : (ω : O) < (Γ₀ : O) * ω :=
    ((Ordinal.omega0_lt_epsilon 0).trans_le hle).trans_le
      (Ordinal.le_mul_left (Γ₀ : O) Ordinal.omega0_pos)
  exact hωlt.ne' h0_mu

/-- Unconditionally in pure `R₂`, `Γ₀ < nativeChainIndex 1` (since `muVal R Γ₀ = Γ₀ * ω < nextEps Γ₀`). -/
theorem gamma0_lt_nativeChainIndex_one
    {R : Rows} (hR : presents (· ≤ 2) false R) :
    (Γ₀ : O) < nativeChainIndex 1 := by
  have hG_ep : (ω : O) ^ (Γ₀ : O) = (Γ₀ : O) := RnGammaZero.omega0_opow_gamma0
  have hG_mu : muVal R (Γ₀ : O) = (Γ₀ : O) * ω := by
    have hmatch := gamma0_mu_match_of_cofinal_smaller_mu hR (cofinal_native_mu_below_gamma0 hR)
    rw [hmatch, Wilken2021.muBase, Wilken2021.baseΩ_one, DotWilkenHeightGammaMu.gamma0_wilken_mu]
  have hμ_lt_next : muVal R (Γ₀ : O) < nextEps (Γ₀ : O) := by
    rw [hG_mu]
    have hE := nextEps_isEps (Γ₀ : O)
    have hω_lt : (ω : O) < nextEps (Γ₀ : O) :=
      (Ordinal.omega0_lt_epsilon 0).trans_le
        ((eps0_lt_gamma0 hR).le.trans (lt_nextEps (Γ₀ : O)).le)
    exact eps_isPrincipal_mul hE (lt_nextEps (Γ₀ : O)) hω_lt
  by_contra hge
  have hle : nativeChainIndex 1 ≤ (Γ₀ : O) := le_of_not_gt hge
  obtain ⟨⟨h1A, h1ep, h1mu⟩, _⟩ := nativeChainIndex_one_isLeast_mu hR
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq] at h1mu
    exact hμ_lt_next.not_ge h1mu
  · have hsm := DotWilkenHeight.no_self_exceeding_below_gamma0 hR (nativeChainIndex 1) hlt h1ep
    exact ((lt_nextEps (nativeChainIndex 1)).trans_le h1mu).not_ge hsm

end SelfExceedingDichotomyAndLandmarks

end LogicUnity.CrossRepo.HeightStopsSmallMuClosure
