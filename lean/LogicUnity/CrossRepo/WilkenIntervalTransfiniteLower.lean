import LogicUnity.CrossRepo.WilkenIntervalTwoTails

/-!
# Lower bound with no finiteness condition on either index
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

variable {R : Rows} (hR : presents (· ≤ 2) false R) {γ t : O}
include hR

theorem transfinite_dvd (γ : O) :
    ∀ j t : O, 0 < t → t < veblen γ t → Terminal R (veblen γ t) γ → (ω : O)^j ∣ t →
      endSlot (veblen γ t) γ γ + lhVal j ≤ lhVal (veblen γ t) := by
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro t _ _ D _
    rw [lhVal_zero,add_zero]
    exact D.base hR
  | add_one j ih =>
    intro t htp l D hdvd
    have v := ((right_le_opow (j+1) one_lt_omega0).trans (dvd_pos_le htp hdvd)).trans_lt l
    have J := (lt_add_one j).trans v
    have M := dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) hdvd
    refine D.step hR J (v.trans D.answer) (ih _ htp l D M) ?_
    have ht_lim : IsSuccLimit t := by
      have hω_dvd : (ω : O) ∣ t := by
        simpa only [opow_one] using
          dvd_trans (opow_dvd_opow_of_le (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j)))) hdvd
      obtain ⟨q, hq⟩ := hω_dvd
      have hqp : 0 < q := by
        by_contra! hq0
        rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hq
        exact htp.ne' hq
      rw [hq]
      exact Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 hqp
    intro z h
    have E : max (max z t) γ < veblen γ t := max_lt (max_lt h l) (D.index_lt hR)
    rw [(isNormal_veblen γ).apply_of_isSuccLimit ht_lim,Ordinal.lt_iSup_iff] at E
    obtain ⟨⟨δ,k⟩,W⟩ := E
    obtain ⟨β,i,b,d⟩ := cofinal_opow_dvd htp hdvd δ k
    have B : max (max z t) γ < veblen γ β := W.trans ((veblen_right_strictMono γ) i)
    have U := (veblen_right_strictMono γ) b
    have Z := (le_max_left _ _).trans_lt B
    have G := b.trans ((le_max_right _ _).trans_lt Z)
    have P := terminal_sector hR D.pos G ((le_max_right _ _).trans_lt B) (U.le.trans D.sector)
      (fun _ p => D.earlier _ (p.trans U))
    exact ⟨_,(le_max_left _ _).trans_lt Z,U,P,ih _ (zero_le.trans_lt i) G P d⟩
  | limit j L ih =>
    intro t p l D d
    have J := ((right_le_opow j one_lt_omega0).trans (dvd_pos_le p d)).trans_lt l
    exact D.limit hR J L fun i g =>
      ih i g t p l D (dvd_trans (opow_dvd_opow_of_le g.le) d)

theorem Terminal.lower (D : Terminal R (veblen γ t) γ) (l : t < veblen γ t) :
    endSlot (veblen γ t) γ γ + lhVal (logend t) ≤ lhVal (veblen γ t) := by
  rcases (zero_le : 0 ≤ t).eq_or_lt with e|p
  · subst t
    rw [logend_zero,lhVal_zero,add_zero]
    exact D.base hR
  exact transfinite_dvd hR γ _ _ p l D (opow_logend_dvd p.ne')

#print axioms transfinite_dvd
#print axioms Terminal.lower

end
end LogicUnity.CrossRepo.WilkenInterval
