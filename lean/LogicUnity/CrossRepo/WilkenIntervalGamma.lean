import LogicUnity.CrossRepo.WilkenIntervalTight
import LogicUnity.CrossRepo.DotWilkenBridgePairedGammaFull

/-!
# Full native and repaired comparison through Γ₀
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
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open DotWilkenBridgeVeblenLower (native_mu_ge_veblen_below_A)
open WilkenBridgeFirstBandNativeWalls (opow_logend_dvd)
open WilkenBridgeTransfiniteLastExpNativeWalls (power_slot_tail_of_opow_dvd
  terminal_wall_lastExp_lower_of_mu terminal_lh2_exact_of_mu)
open DotWilkenBridgeBelowGamma (last_veblen_level_of_eps_below_gamma)
open HeightThetaGammaZero (veblenShift)
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le cofinal_opow_dvd)
open DotWilkenBridgePowerTerminal (powerTail)
open DotWilkenBridgePowerCopy (power_tail_succ_of_cofinal_copy)
open private dvd_pos_le lhVal_succ_eq from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls

open DotWilkenBridgeBelowGamma (wilken_mu_at_shifted_veblen)
open DotWilkenBridgePairedGammaFull (gamma_full_comparison)
open WilkenBridgeNonEpsWallReduction (all_walls_below_gamma0_iff_limit_eps)

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a x γ t : O}
include hR

theorem wall_of_proper (p : 0 < γ) (g : γ < Γ₀)
    (l : t < veblen γ t) (s : veblen γ t < Γ₀)
    (Y : ExactWall (lastExp γ)) (Z : ExactWall (logend t)) : ExactWall (veblen γ t) := by
  unfold ExactWall at *
  rw [(native_proper hR p l s).2.2,total_proper p g l s,Y,Z]

/-- In both coordinates the needed exponent is strictly smaller
than the Veblen value, including when γ itself is epsilon. -/
theorem walls_gamma (h : x < Γ₀) :
    kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x := by
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    refine (all_walls_below_gamma0_iff_limit_eps hR (Order.add_one_le_of_lt h)).2
      (fun a A ep _ => ?_) x (lt_add_one x)
    have ax := Order.lt_add_one_iff.1 A
    have L := ax.trans_lt h
    obtain ⟨γ,g,p,t,rfl,N⟩ := last_veblen_level_of_eps_below_gamma L ep
    have l := proper_of_last N
    have J := (proper_terminal hR p l L).index_lt hR
    have B := (lastExp_le_self γ).trans_lt (J.trans_le ax)
    have C := (logend_le_self _).trans_lt (l.trans_le ax)
    exact wall_of_proper hR p g l L (ih _ B (B.trans h)).2 (ih _ C (C.trans h)).2

theorem mu_gamma (h : a < Γ₀) (ep : IsEps a) : muVal R a = muBase 1 a := by
  obtain ⟨γ,g,p,t,rfl,N⟩ := last_veblen_level_of_eps_below_gamma h ep
  exact (proper_terminal hR p (proper_of_last N) h).power.trans
    (wilken_mu_at_shifted_veblen p g h).symm

theorem agreement_gamma (h : a < Γ₀) (ep : IsEps a) : Agreement R a := by
  have D := all_eps_below_gamma0_bridge hR h ep
  have M := mu_gamma hR h ep
  exact ⟨D.1,M,fun j l => D.2.2.2.2.1 j (l.trans_eq M),(walls_gamma hR h).2⟩

/-- Every x ≤ Γ₀, including all non-epsilon arguments and the endpoint.
At epsilon numbers the comparison includes every index up to native μ. -/
theorem through_gamma : CompleteThrough R Γ₀ := by
  intro x h
  rcases h.eq_or_lt with rfl|l
  · have J : Agreement R Γ₀ := gamma_full_comparison hR
    exact ⟨J.1,J.2.2.2,fun _ => J⟩
  have D := walls_gamma hR l
  exact ⟨D.1,D.2,agreement_gamma hR l⟩

#print axioms wall_of_proper
#print axioms walls_gamma
#print axioms mu_gamma
#print axioms agreement_gamma
#print axioms through_gamma

end
end LogicUnity.CrossRepo.WilkenInterval
