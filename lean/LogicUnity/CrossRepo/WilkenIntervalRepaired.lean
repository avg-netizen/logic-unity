import LogicUnity.CrossRepo.WilkenIntervalIndex

/-!
# The repaired wall on a transfinite interval

This extends the shift calculation from WilkenBridgePhiTwoOmegaExactWalls.
The distinction between finite offsets and larger offsets is local to the interval.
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

open WilkenBridgeFiniteVeblenBands (wilken_lambda_at_shifted_veblen wilken_lambda_at_succ_shifted_veblen)
open HeightThetaGammaZero (omega0_lt_gamma0_local veblenShift isVeblenFixAddNat le_veblenShift)
open WilkenBridgeAllEpsBelowGamma0Walls (shifted_veblen_repaired_global_wall_exact)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_add_one)
open private thetaLim_stdΩ_one_add_eq veblenShift_one_le_add_one gamma0_add_lt
  from LogicUnity.CrossRepo.WilkenBridgePhiTwoOmegaExactWalls

set_option maxHeartbeats 900000

/-- The repaired terminal sum on the whole open interval. -/
theorem repaired {k ξ : O} (upper : landmark (k + 1) < Γ₀)
    (hlo : landmark k < ξ) (hhi : ξ < landmark (k + 1)) :
    zetaDeg stdΩ (ε_ ξ) = logend ξ ∧
    (trackingPair [] (ε_ ξ)).total =
      ε_ ξ * (ω + 1) + (trackingPair [] (logend ξ)).total := by
  have h1Γ : (1 : O) < Γ₀ := one_lt_omega0.trans omega0_lt_gamma0_local
  have ⟨_, ea_hi⟩ := eps_between_landmark hlo hhi
  have eaΓ : ε_ ξ < Γ₀ := ea_hi.trans (upper)
  have hlast1 : lastExp (1 : O) = 0 := by
    simpa only [zero_add] using lastExp_add_one 0
  have hzero_tot : (trackingPair [] (0 : O)).total = 0 := by
    have h := WilkenLocation.zero_wall
    unfold ExactWall at h
    rw [lhVal_zero] at h
    exact h.symm
  -- Find `t` with `veblenShift 1 t = ξ`
  have ht_ex : ∃ t : O, veblenShift 1 t = ξ ∧
      (∀ m : ℕ, ξ = landmark k + ((m + 1 : ℕ) : O) → t = landmark k + (m : O)) ∧
      (landmark k + ω ≤ ξ → t = ξ) := by
    by_cases hfin : ξ < landmark k + ω
    · have hdiff : ξ - landmark k < ω := by
        have hsum : landmark k + (ξ - landmark k) = ξ := Ordinal.add_sub_cancel_of_le hlo.le
        exact (add_lt_add_iff_left (landmark k)).1 (hsum.symm ▸ hfin)
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiff
      have hsum : landmark k + (n : O) = ξ := by
        rw [← hn, Ordinal.add_sub_cancel_of_le hlo.le]
      cases n with
      | zero =>
        exact absurd (by simpa using hsum) hlo.ne
      | succ m =>
        refine ⟨landmark k + (m : O), ?_, ?_, ?_⟩
        · have hfix : isVeblenFixAddNat 1 (landmark k + (m : O)) :=
            ⟨landmark k, veblen_veblen_of_lt one_lt_two (k : O), m, rfl⟩
          unfold veblenShift
          rw [if_pos hfix, add_assoc, ← Nat.cast_succ, hsum]
        · intro m' hm'
          have hmm' : ((m + 1 : ℕ) : O) = ((m' + 1 : ℕ) : O) :=
            add_left_cancel (hsum.trans hm')
          have : m = m' := by
            have : m + 1 = m' + 1 := Nat.cast_injective hmm'
            omega
          rw [this]
        · intro hge; exact absurd (hfin.trans_le hge) (lt_irrefl _)
    · push Not at hfin
      have hnofix : ¬ isVeblenFixAddNat 1 ξ := by
        rintro ⟨f, hf, m, hfm⟩
        have hmem : f ∈ Set.range (deriv (veblen 1)) := by
          rw [mem_range_deriv (isNormal_veblen 1)]; exact hf
        obtain ⟨δ, hδ⟩ := hmem
        have hveb2 : veblen 2 δ = f := by
          rw [show (2 : O) = 1 + 1 by norm_num, veblen_add_one]; exact hδ
        rcases le_or_gt δ k with hδle | hδgt
        · have hf_le : f ≤ landmark k := hveb2 ▸ (veblen_right_strictMono 2).monotone hδle
          have hlt : ξ < landmark k + ω := by
            rw [hfm]
            exact (add_le_add hf_le le_rfl).trans_lt
              ((add_lt_add_iff_left (landmark k)).2 (natCast_lt_omega0 m))
          exact hlt.not_ge hfin
        · have hphi_le : landmark (k + 1) ≤ f :=
            hveb2 ▸ (veblen_right_strictMono 2).monotone
              (Order.add_one_le_of_lt hδgt)
          exact hhi.not_ge (hphi_le.trans (hfm ▸ le_self_add))
      refine ⟨ξ, ?_, ?_, fun _ => rfl⟩
      · unfold veblenShift; rw [if_neg hnofix]
      · intro m hm
        have hlt : ξ < landmark k + ω :=
          hm ▸ (add_lt_add_iff_left (landmark k)).2 (natCast_lt_omega0 (m + 1))
        exact absurd (hlt.trans_le hfin) (lt_irrefl _)
  obtain ⟨t, ht_sh, ht_fin, ht_inf⟩ := ht_ex
  have ha_eq : veblen 1 (veblenShift 1 t) = ε_ ξ := by
    rw [ht_sh, HeightThetaGammaZero.veblen_one_eq_epsilon]
  have heg : veblen 1 (veblenShift 1 t) < Γ₀ := ha_eq.symm ▸ eaΓ
  -- Compute `zetaDeg stdΩ (ε_ ξ) = logend ξ`
  have hzeta : zetaDeg stdΩ (ε_ ξ) = logend ξ := by
    obtain ⟨_, _, hD, hE, _⟩ := wilken_lambda_at_shifted_veblen zero_lt_one h1Γ heg
    rw [ha_eq] at hD hE
    by_cases hfin : ξ < landmark k + ω
    · have hdiff : ξ - landmark k < ω := by
        have hsum : landmark k + (ξ - landmark k) = ξ := Ordinal.add_sub_cancel_of_le hlo.le
        exact (add_lt_add_iff_left (landmark k)).1 (hsum.symm ▸ hfin)
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiff
      have hsum : landmark k + (n : O) = ξ := by
        rw [← hn, Ordinal.add_sub_cancel_of_le hlo.le]
      cases n with
      | zero => exact absurd (by simpa using hsum) hlo.ne
      | succ m =>
        have hlog0 : logend ξ = 0 := by
          rw [← hsum, Nat.cast_succ, ← add_assoc]
          exact logend_add_one _
        rw [hlog0]
        have htm : t = landmark k + (m : O) := ht_fin m hsum.symm
        cases m with
        | zero =>
          have ht_pk : t = landmark k := by simpa using htm
          change (if IsSupPt stdΩ (argD stdΩ (ε_ ξ)) (argE stdΩ (ε_ ξ)) then 0 else
            logend (argE stdΩ (ε_ ξ))) = 0
          rw [hD, mul_one, hE, ht_pk]
          have hsup : IsSupPt stdΩ (stdΩ 1) (landmark k) := by
            intro j hj
            have hjΓ : j < Γ₀ := hj.trans ((landmark_mono (lt_add_one k)).trans upper)
            rw [thetaLim_stdΩ_one_add_eq hjΓ, HeightThetaGammaZero.veblen_one_eq_epsilon]
            have hpk_lim : IsSuccLimit (landmark k) :=
              NativeMuFirstLevel.eps_limit (landmark_isEps k) (one_lt_of_eps (landmark_isEps k)).pos
            have hsh_lt : veblenShift 1 j < landmark k :=
              (veblenShift_one_le_add_one j).trans_lt (hpk_lim.add_one_lt hj)
            exact ((((veblen_right_strictMono 1) hsh_lt).trans_eq
              (by rw [HeightThetaGammaZero.veblen_one_eq_epsilon]; exact landmark_epsilon_fixed k)).le)
          rw [if_pos hsup]
        | succ m' =>
          have ht_succ : t = (landmark k + (m' : O)) + 1 := by
            rw [htm, Nat.cast_succ, add_assoc]
          have h1 := (wilken_lambda_at_succ_shifted_veblen zero_lt_one h1Γ
            (ht_succ ▸ heg)).1
          rw [← ht_succ, ha_eq] at h1
          exact h1
    · push Not at hfin
      have ht_eq : t = ξ := ht_inf hfin
      change (if IsSupPt stdΩ (argD stdΩ (ε_ ξ)) (argE stdΩ (ε_ ξ)) then 0 else
        logend (argE stdΩ (ε_ ξ))) = logend ξ
      rw [hD, mul_one, hE, ht_eq]
      rcases Ordinal.zero_or_succ_or_isSuccLimit ξ with rfl | ⟨γ, rfl⟩ | hξlim
      · exact absurd hlo (not_lt_of_ge zero_le)
      · rw [Order.succ_eq_add_one, logend_add_one γ]
        split_ifs <;> rfl
      · have hnsup : ¬ IsSupPt stdΩ (stdΩ 1) ξ := by
          intro hsup
          have hle_j : ∀ j < ξ, ε_ j ≤ ξ := by
            intro j hj
            have hjΓ : j < Γ₀ := hj.trans (hhi.trans (upper))
            have hstep : ε_ j ≤ thetaLim stdΩ 0 (stdΩ 1 + j) := by
              rw [thetaLim_stdΩ_one_add_eq hjΓ, ← HeightThetaGammaZero.veblen_one_eq_epsilon]
              exact (veblen_right_strictMono 1).monotone (le_veblenShift 1 j)
            exact hstep.trans (hsup j hj)
          have hε_le : ε_ ξ ≤ ξ := by
            change veblen 1 ξ ≤ ξ
            rw [(isNormal_veblen 1).apply_of_isSuccLimit hξlim]
            exact Ordinal.iSup_le fun j => hle_j j.1 j.2
          exact (lt_eps_of_between_landmark hlo hhi).not_ge hε_le
        rw [if_neg hnsup]
  refine ⟨hzeta, ?_⟩
  have hwall := shifted_veblen_repaired_global_wall_exact zero_lt_one h1Γ heg
  dsimp only at hwall
  rw [ha_eq, opow_one, mul_one, hlast1, hzero_tot, add_zero, hzeta, ← mul_add_one] at hwall
  exact hwall

#print axioms repaired

end
end LogicUnity.CrossRepo.WilkenInterval
