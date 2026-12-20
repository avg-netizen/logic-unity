import LogicUnity.CrossRepo.WilkenIntervalOmega

/-!
# The terminal exponent of a shifted Veblen argument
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
open DotWilkenBridgeBelowGamma (exists_veblenShift_of_not_fixed)
open HeightThetaGammaZero (veblenShift_zero veblenShift_add_one veblenShift_strictMono
  veblenShift_lt_of_isSuccLimit lt_veblen_veblenShift le_veblenShift isVeblenFixAddNat)
open WilkenBridgeAllEpsBelowGamma0Walls (shifted_veblen_repaired_global_wall_exact)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_add_one)
open WilkenBridgeFiniteVeblenBands (wilken_lambda_at_shifted_veblen)

variable {γ t : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (h : veblen γ (veblenShift γ t) < Γ₀)
include gp gΓ h

theorem earlier_theta {x : O} (l : x < t) :
    thetaLim stdΩ 0 (stdΩ 1 * γ + x) = veblen γ (veblenShift γ x) := by
  have J := ((veblen_right_strictMono γ) (veblenShift_strictMono γ l)).trans h
  obtain ⟨V,D,_⟩ := wilken_lambda_at_shifted_veblen gp gΓ J
  rw [← D]
  exact (IsTheta0.spec stdLadder V).2.2

theorem sup_iff_fixed (L : IsSuccLimit t) :
    IsSupPt stdΩ (stdΩ 1 * γ) t ↔ veblen γ t = t := by
  constructor
  · intro S
    apply le_antisymm _ (right_le_veblen γ t)
    rw [(isNormal_veblen γ).apply_of_isSuccLimit L]
    apply Ordinal.iSup_le
    intro x
    have H := S x x.2
    rw [earlier_theta gp gΓ h x.2] at H
    exact (veblen_le_veblen_iff_right.2 (le_veblenShift γ _)).trans H
  · intro E x l
    rw [earlier_theta gp gΓ h l]
    exact ((veblen_right_strictMono γ) (veblenShift_lt_of_isSuccLimit L l)).le.trans_eq E

omit gp gΓ h in
theorem shifted_limit_iff (L : IsSuccLimit t) :
    isVeblenFixAddNat γ t ↔ veblen γ t = t := by
  refine ⟨?_,fun E => ⟨t,E,0,by simp⟩⟩
  rintro ⟨s,E,k,g⟩
  cases k with
  | zero => simpa only [g,Nat.cast_zero,add_zero] using E
  | succ k =>
    rw [Nat.cast_succ,← add_assoc] at g
    have U := L.add_one_lt ((lt_add_one _).trans_eq g.symm)
    exact (g.le.not_gt U).elim

/-- The shift inserts a successor precisely where the unshifted
limit index is a supremum point. -/
theorem degree_shift :
    zetaDeg stdΩ (veblen γ (veblenShift γ t)) = logend (veblenShift γ t) := by
  obtain ⟨_,_,D,E,_⟩ := wilken_lambda_at_shifted_veblen gp gΓ h
  unfold zetaDeg
  rw [D,E]
  rcases Ordinal.zero_or_succ_or_isSuccLimit t with rfl|⟨s,rfl⟩|L
  · rw [veblenShift_zero,Wilken2021.logend_eq_zero_iff.2 (Or.inl rfl)]
    split <;> rfl
  · rw [Order.succ_eq_add_one,veblenShift_add_one,logend_add_one,logend_add_one]
    split <;> rfl
  rw [sup_iff_fixed gp gΓ h L]
  unfold veblenShift
  rw [shifted_limit_iff L]
  split <;> simp only [logend_add_one]

omit h in
theorem degree_proper (l : t < veblen γ t) (H : veblen γ t < Γ₀) :
    zetaDeg stdΩ (veblen γ t) = logend t := by
  obtain ⟨s,rfl⟩ := exists_veblenShift_of_not_fixed l.ne'
  exact degree_shift gp gΓ H

omit h in
theorem total_proper (l : t < veblen γ t) (H : veblen γ t < Γ₀) :
    let a := veblen γ t
    (trackingPair [] a).total =
      a * (ω : O)^γ + a*γ + (trackingPair [] (lastExp γ)).total +
        (trackingPair [] (logend t)).total := by
  obtain ⟨s,rfl⟩ := exists_veblenShift_of_not_fixed l.ne'
  have X := shifted_veblen_repaired_global_wall_exact gp gΓ H
  dsimp only at X
  rw [degree_shift gp gΓ H] at X
  exact X

#print axioms sup_iff_fixed
#print axioms degree_shift
#print axioms degree_proper
#print axioms total_proper

end
end LogicUnity.CrossRepo.WilkenInterval
