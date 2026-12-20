import LogicUnity.CrossRepo.WilkenIntervalIndex

/-!
# Native lower bounds in a binary Veblen interval

The divisibility induction from A-R2189 needs only μ = ω in this
open interval and an endpoint below Γ₀.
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

open Alexander313.Carlson (coreBound)
open DotWilkenBridgeOmegaTerminal (terminal_wall_omega_bounds)
open DotWilkenBridgeOmegaCopy (omegaTail omega_tail_succ_of_cofinal_copy)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le cofinal_opow_dvd)
open WilkenBridgeFirstBandNativeWalls (opow_logend_dvd lhVal_succ_eq)
open private dvd_pos_le_local from LogicUnity.CrossRepo.WilkenBridgePhiTwoOmegaExactWalls

set_option maxHeartbeats 900000

/-- Divisibility of the index by a power of ω provides enough
room at the native endpoint for the wall of that power's exponent. -/
theorem OmegaGap.lower_of_dvd {R : Rows} (hR : presents (· ≤ 2) false R) {k : O}
    (upper : landmark (k + 1) < Γ₀) (G : OmegaGap R k) :
    ∀ j < landmark (k + 1), ∀ ξ : O, landmark k < ξ → ξ < landmark (k + 1) → (ω : O) ^ j ∣ ξ →
      omegaTail R (ε_ ξ) (lhVal j) ≤ lhVal (ε_ ξ) := by
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro _ ξ hlo hhi _
    have ⟨ea_lo, ea_hi⟩ := eps_between_landmark hlo hhi
    have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
    have aa : ε_ ξ < A := ea_hi.trans (upper.trans RnGammaZero.gamma0_lt_canonicalAnswer)
    have μa : muVal R (ε_ ξ) = ω := (G.data hR upper ea_lo ea_hi ep).2.2
    simpa only [omegaTail, lhVal_zero, add_zero] using
      (terminal_wall_omega_bounds hR aa ep μa).1
  | add_one j ih =>
    intro hj1 ξ hlo hhi hdvd
    have hj : j < landmark (k + 1) := (lt_add_one j).trans hj1
    have ⟨ea_lo, ea_hi⟩ := eps_between_landmark hlo hhi
    have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
    have aa : ε_ ξ < A := ea_hi.trans (upper.trans RnGammaZero.gamma0_lt_canonicalAnswer)
    have hsec := G.data hR upper ea_lo ea_hi ep
    have μa : muVal R (ε_ ξ) = ω := hsec.2.2
    have hξp : 0 < ξ := (one_lt_of_eps (landmark_isEps k)).pos.trans hlo
    have hdvd_j : (ω : O) ^ j ∣ ξ := dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) hdvd
    have reach : omegaTail R (ε_ ξ) (lhVal j) ≤ lhVal (ε_ ξ) := ih hj ξ hlo hhi hdvd_j
    have j_lt_ξ : j < ξ :=
      (lt_add_one j).trans_le ((right_le_opow (j + 1) one_lt_omega0).trans (dvd_pos_le_local hξp hdvd))
    have j_lt_a : j < ε_ ξ := j_lt_ξ.trans (lt_eps_of_between_landmark hlo hhi)
    have lhj_lt_k : lhVal j < kappaVal R (ε_ ξ) := lhVal_lt_kappaVal_of_lt hR j_lt_a aa
    have hξ_lim : IsSuccLimit ξ := by
      have hω_dvd : (ω : O) ∣ ξ := by
        simpa only [opow_one] using
          dvd_trans (opow_dvd_opow_of_le (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j)))) hdvd
      obtain ⟨q, hq⟩ := hω_dvd
      have hqp : 0 < q := by
        by_contra! hq0
        rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hq
        exact hξp.ne' hq
      rw [hq]
      exact Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 hqp
    have cof : ∀ z < ε_ ξ, ∃ β, z < β ∧ β < ε_ ξ ∧ (ω : O) ^ β = β ∧ muVal R β = ω ∧
        omegaTail R β (lhVal j) ≤ lhVal β := by
      intro z hz
      have hsup : ε_ ξ = ⨆ δ : Set.Iio ξ, ε_ δ.1 := by
        simpa only [HeightThetaGammaZero.veblen_one_eq_epsilon] using
          (isNormal_veblen 1).apply_of_isSuccLimit hξ_lim
      rw [hsup] at hz
      obtain ⟨⟨δ, hδξ⟩, hzδ⟩ := (Ordinal.lt_iSup_iff).1 hz
      let δ' : O := max δ (landmark k)
      have hδ'_lt : δ' < ξ := max_lt hδξ hlo
      obtain ⟨γ, hδ'γ, hγξ, hγdvd⟩ := cofinal_opow_dvd hξp hdvd δ' hδ'_lt
      have hγlo : landmark k < γ := (le_max_right δ (landmark k)).trans_lt hδ'γ
      have hγhi : γ < landmark (k + 1) := hγξ.trans hhi
      have ⟨eγ_lo, eγ_hi⟩ := eps_between_landmark hγlo hγhi
      have epγ : IsEps (ε_ γ) := omega0_opow_epsilon _
      have hδγ : δ < γ := (le_max_left δ (landmark k)).trans_lt hδ'γ
      refine ⟨ε_ γ, hzδ.trans ((veblen_right_strictMono 1) hδγ),
        (veblen_right_strictMono 1) hγξ, epγ,
        (G.data hR upper eγ_lo eγ_hi epγ).2.2, ih hj γ hγlo hγhi hγdvd⟩
    have bc : omegaTail R (ε_ ξ) (lhVal j) + 1 < coreBound :=
      (HeightCoreThetaDichotomy.coreBound_isSuccLimit).add_one_lt
        (reach.trans_lt (lhVal_lt_coreBound aa))
    have hR1 : R 1 (kappaVal R (ε_ ξ)) (omegaTail R (ε_ ξ) (lhVal j) + 1) :=
      omega_tail_succ_of_cofinal_copy hR aa ep μa lhj_lt_k reach cof bc
    have hle : omegaTail R (ε_ ξ) (lhVal j) + 1 ≤ lhVal (ε_ ξ) :=
      (kappaVal_spec hR aa).2.1.2 hR1
    rw [lhVal_succ_eq hR (hj1.trans (upper.trans RnGammaZero.gamma0_lt_canonicalAnswer))]
    simpa only [omegaTail, add_assoc] using hle
  | limit j hjlim ih =>
    intro hjhi ξ hlo hhi hdvd
    have ⟨ea_lo, ea_hi⟩ := eps_between_landmark hlo hhi
    have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
    have aa : ε_ ξ < A := ea_hi.trans (upper.trans RnGammaZero.gamma0_lt_canonicalAnswer)
    have jA : j < A := hjhi.trans (upper.trans RnGammaZero.gamma0_lt_canonicalAnswer)
    obtain ⟨a1, ai⟩ := admissible_epsilon ep
    have hξp : 0 < ξ := (one_lt_of_eps (landmark_isEps k)).pos.trans hlo
    have j_le_ξ : j ≤ ξ :=
      (right_le_opow j one_lt_omega0).trans (dvd_pos_le_local hξp hdvd)
    have j_lt_a : j < ε_ ξ := j_le_ξ.trans_lt (lt_eps_of_between_landmark hlo hhi)
    have hreach_k : omegaTail R (ε_ ξ) (kappaVal R j) ≤ lhVal (ε_ ξ) := by
      by_contra! hlt
      have hbase : kappaVal R (ε_ ξ) * (ω + 1) ≤ lhVal (ε_ ξ) :=
        (terminal_wall_omega_bounds hR aa ep
          (G.data hR upper ea_lo ea_hi ep).2.2).1
      let y := lhVal (ε_ ξ) - kappaVal R (ε_ ξ) * (ω + 1)
      have hxy : kappaVal R (ε_ ξ) * (ω + 1) + y = lhVal (ε_ ξ) :=
        Ordinal.add_sub_cancel_of_le hbase
      have hy_lt : y < kappaVal R j := by
        rw [omegaTail] at hlt
        exact (add_lt_add_iff_left _).1 (hxy.trans_lt hlt)
      have ht : kIndex y < j := (lt_kappaVal_iff_kIndex_lt hR jA).1 hy_lt
      have ht1 : kIndex y + 1 < j := hjlim.add_one_lt ht
      have hmem := (kIndex_eq_iff_mem_compI hR (ht.trans jA)).1 rfl
      have hy_lt_succ : y < lhVal (kIndex y + 1) := by
        rw [lhVal_succ_eq hR (ht1.trans jA)]
        exact Order.lt_add_one_iff.2 hmem.2
      have htdvd : (ω : O) ^ (kIndex y + 1) ∣ ξ := dvd_trans (opow_dvd_opow_of_le ht1.le) hdvd
      have hstep := ih (kIndex y + 1) ht1 (ht1.trans hjhi) ξ hlo hhi htdvd
      exact lt_irrefl _ ((hxy.symm ▸ (add_lt_add_iff_left _).2 hy_lt_succ).trans_le hstep)
    have hkj_pos : 0 < kappaVal R j := hjlim.pos.trans_le (le_kappaVal hR jA)
    have hkj_le_lhj : kappaVal R j ≤ lhVal j := kappaVal_le_lhVal hR jA
    have hlhj_le_ka : lhVal j ≤ kappaVal R (ε_ ξ) :=
      (lhVal_lt_kappaVal_of_lt hR j_lt_a aa).le
    have hRj : R 1 (kappaVal R j) (lhVal j) := (kappaVal_spec hR jA).2.1.1
    have hRlift : R 1 (omegaTail R (ε_ ξ) (kappaVal R j)) (omegaTail R (ε_ ξ) (lhVal j)) :=
      (smallInterval_recurrence hR a1 aa ai (ω + 1) (kappaVal R j) (lhVal j)
        hkj_pos hkj_le_lhj hlhj_le_ka).1.2 hRj
    have hka_le_w : kappaVal R (ε_ ξ) ≤ omegaTail R (ε_ ξ) (kappaVal R j) :=
      (Ordinal.le_mul_left _ (omega0_pos.trans (lt_add_one _))).trans le_self_add
    have hRbase : R 1 (kappaVal R (ε_ ξ)) (omegaTail R (ε_ ξ) (kappaVal R j)) :=
      (laws hR).between (kappaVal_spec hR aa).2.1.1 hka_le_w hreach_k
    exact (kappaVal_spec hR aa).2.1.2 ((laws hR).trans hRbase hRlift)

theorem OmegaGap.lower {R : Rows} (hR : presents (· ≤ 2) false R)
    {k ξ : O} (upper : landmark (k + 1) < Γ₀) (G : OmegaGap R k)
    (hlo : landmark k < ξ) (hhi : ξ < landmark (k + 1)) :
    ε_ ξ * (ω + 1) + lhVal (logend ξ) ≤ lhVal (ε_ ξ) := by
  have ⟨ea_lo, ea_hi⟩ := eps_between_landmark hlo hhi
  have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
  have hsec := G.data hR upper ea_lo ea_hi ep
  have ka : kappaVal R (ε_ ξ) = ε_ ξ := hsec.1.trans hsec.2.1
  have hξ0 : ξ ≠ 0 := ((one_lt_of_eps (landmark_isEps k)).pos.trans hlo).ne'
  have hstep := G.lower_of_dvd hR upper (logend ξ)
    ((logend_le_self ξ).trans_lt hhi) ξ hlo hhi (opow_logend_dvd hξ0)
  simpa only [omegaTail, ka] using hstep

#print axioms OmegaGap.lower_of_dvd
#print axioms OmegaGap.lower

end
end LogicUnity.CrossRepo.WilkenInterval
