import LogicUnity.CrossRepo.WilkenIntervalTest

/-!
# Lower walls for all proper finite-level arguments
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

/-- The induction hypotheses at a proper Veblen argument. We impose no
restriction to the first interval before the function's first fixed point. -/
structure Earlier (R : Rows) (n : ℕ) (t : O) : Prop where
  proper : t < veblen ((n+1:ℕ) : O) t
  small : veblen ((n+1:ℕ) : O) t < Γ₀
  realized : ∀ z < veblen ((n+1:ℕ) : O) t, Realized R z

variable {R : Rows} (hR : presents (· ≤ 2) false R) {n : ℕ} {t : O}
include hR

theorem Earlier.mu (H : Earlier R n t) :
    muVal R (veblen ((n+1:ℕ) : O) t) = (ω : O)^((n+1:ℕ) : O) :=
  (H.realized t H.proper).mu hR (k:=n) H.small H.proper

/-- Extend the index-divisibility argument of
`WilkenBridgeFiniteVeblenNativeWalls.finite_band_native_wall_lower_of_dvd`.
At a limit we restrict to arguments γ whose values exceed both the
requested cutoff and t. This ensures that γ too is a proper argument. -/
theorem lower_dvd (n : ℕ) :
    ∀ j < A, ∀ t : O, 0 < t → Earlier R n t → (ω : O) ^ j ∣ t →
      powerTail R (veblen ((n + 1 : ℕ) : O) t) ((n + 1 : ℕ) : O) (lhVal j) ≤
        lhVal (veblen ((n + 1 : ℕ) : O) t) := by
  let m : O := ((n + 1 : ℕ) : O)
  have mp : (0 : O) < m := by change (0 : O) < ((n + 1 : ℕ) : O); exact_mod_cast Nat.succ_pos n
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro _ t _ ht _
    let a := veblen m t
    have aA : a < A := ht.small.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have ep : IsEps a := veblen_isEps_nat n t
    have hμ : muVal R a = (ω : O) ^ m := ht.mu hR
    have hsm : muVal R a < a := hμ.symm ▸ opow_nat_lt_veblen n t
    simpa only [powerTail, lhVal_zero, add_zero] using
      (terminal_wall_power_bounds hR aA ep mp hμ.symm hsm).1
  | add_one j ih =>
    intro hj1 t htp htf hdvd
    let a := veblen m t
    have hj : j < A := (lt_add_one j).trans hj1
    have aA : a < A := htf.small.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have ep : IsEps a := veblen_isEps_nat n t
    have hμ : muVal R a = (ω : O) ^ m := htf.mu hR
    have hsm : (ω : O) ^ m < a := opow_nat_lt_veblen n t
    have hdvd_j : (ω : O) ^ j ∣ t := dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) hdvd
    have reach : powerTail R a m (lhVal j) ≤ lhVal a := ih hj t htp htf hdvd_j
    have j_lt_t : j < t :=
      (lt_add_one j).trans_le ((right_le_opow (j + 1) one_lt_omega0).trans (dvd_pos_le htp hdvd))
    have j_lt_a : j < a := j_lt_t.trans htf.proper
    have lhj_lt_k : lhVal j < kappaVal R a := lhVal_lt_kappaVal_of_lt hR j_lt_a aA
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
    have cof : ∀ z < a, ∃ β, z < β ∧ β < a ∧ (ω : O) ^ β = β ∧ muVal R β = (ω : O) ^ m ∧
        powerTail R β m (lhVal j) ≤ lhVal β := by
      intro z hz
      have hsup : a = ⨆ δ : Set.Iio t, veblen m δ.1 :=
        (isNormal_veblen m).apply_of_isSuccLimit ht_lim
      have H : max z t < a := max_lt hz htf.proper
      rw [hsup] at H
      obtain ⟨⟨δ, hδt⟩, hzδ⟩ := (Ordinal.lt_iSup_iff).1 H
      obtain ⟨γ, hδγ, hγt, hγdvd⟩ := cofinal_opow_dvd htp hdvd δ hδt
      have hγp : 0 < γ := zero_le.trans_lt hδγ
      have G : max z t < veblen m γ := hzδ.trans ((veblen_right_strictMono m) hδγ)
      have U := (veblen_right_strictMono m) hγt
      have D : Earlier R n γ :=
        ⟨hγt.trans ((le_max_right _ _).trans_lt G),U.trans htf.small,
          fun _ h => htf.realized _ (h.trans U)⟩
      exact ⟨_,(le_max_left _ _).trans_lt G,U,veblen_isEps_nat n γ,
        D.mu hR,ih hj γ hγp D hγdvd⟩
    have bc : powerTail R a m (lhVal j) + 1 < coreBound :=
      HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt
        (reach.trans_lt (lhVal_lt_coreBound aA))
    have hR1 : R 1 (kappaVal R a) (powerTail R a m (lhVal j) + 1) :=
      power_tail_succ_of_cofinal_copy hR aA ep mp hμ hsm lhj_lt_k reach cof bc
    have hle : powerTail R a m (lhVal j) + 1 ≤ lhVal a :=
      (kappaVal_spec hR aA).2.1.2 hR1
    rw [lhVal_succ_eq hR hj1]
    simpa only [powerTail, add_assoc] using hle
  | limit j hjlim ih =>
    intro hjf t htp htf hdvd
    let a := veblen m t
    have aA : a < A := htf.small.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have ep : IsEps a := veblen_isEps_nat n t
    obtain ⟨a1, ai⟩ := admissible_epsilon ep
    have hμ : muVal R a = (ω : O) ^ m := htf.mu hR
    have hsm : muVal R a < a := hμ.symm ▸ opow_nat_lt_veblen n t
    have j_le_t : j ≤ t :=
      (right_le_opow j one_lt_omega0).trans (dvd_pos_le htp hdvd)
    have j_lt_a : j < a := j_le_t.trans_lt htf.proper
    -- Step 1: reach `powerTail R a m (kappaVal R j)` via `kIndex`
    have hbase : kappaVal R a * ((ω : O) ^ m + m) ≤ lhVal a := by
      simpa only [powerTail, add_zero] using
        (terminal_wall_power_bounds hR aA ep mp hμ.symm hsm).1
    have hreach_k : powerTail R a m (kappaVal R j) ≤ lhVal a := by
      by_contra! hlt
      let y := lhVal a - kappaVal R a * ((ω : O) ^ m + m)
      have hxy : kappaVal R a * ((ω : O) ^ m + m) + y = lhVal a :=
        Ordinal.add_sub_cancel_of_le hbase
      have hy_lt : y < kappaVal R j := by
        rw [powerTail] at hlt
        exact (add_lt_add_iff_left _).1 (hxy.trans_lt hlt)
      have ht' : kIndex y < j := (lt_kappaVal_iff_kIndex_lt hR hjf).1 hy_lt
      have ht1 : kIndex y + 1 < j := hjlim.add_one_lt ht'
      have hmem := (kIndex_eq_iff_mem_compI hR (ht'.trans hjf)).1 rfl
      have hy_lt_succ : y < lhVal (kIndex y + 1) := by
        rw [lhVal_succ_eq hR (ht1.trans hjf)]
        exact Order.lt_add_one_iff.2 hmem.2
      have htdvd : (ω : O) ^ (kIndex y + 1) ∣ t := dvd_trans (opow_dvd_opow_of_le ht1.le) hdvd
      have hstep := ih (kIndex y + 1) ht1 (ht1.trans hjf) t htp htf htdvd
      exact lt_irrefl _ ((hxy.symm ▸ (add_lt_add_iff_left _).2 hy_lt_succ).trans_le hstep)
    -- Step 2: lift `R 1 (kappaVal R j) (lhVal j)` via `smallInterval_recurrence`
    have hkj_pos : 0 < kappaVal R j := hjlim.pos.trans_le (le_kappaVal hR hjf)
    have hkj_le_lhj : kappaVal R j ≤ lhVal j := kappaVal_le_lhVal hR hjf
    have hlhj_le_ka : lhVal j ≤ kappaVal R a :=
      (lhVal_lt_kappaVal_of_lt hR j_lt_a aA).le
    have hRj : R 1 (kappaVal R j) (lhVal j) := (kappaVal_spec hR hjf).2.1.1
    have hRlift : R 1 (powerTail R a m (kappaVal R j)) (powerTail R a m (lhVal j)) :=
      (smallInterval_recurrence hR a1 aA ai ((ω : O) ^ m + m) (kappaVal R j) (lhVal j)
        hkj_pos hkj_le_lhj hlhj_le_ka).1.2 hRj
    have hka_le_w : kappaVal R a ≤ powerTail R a m (kappaVal R j) :=
      (Ordinal.le_mul_left _ ((opow_pos m omega0_pos).trans_le le_self_add)).trans le_self_add
    have hRbase : R 1 (kappaVal R a) (powerTail R a m (kappaVal R j)) :=
      (laws hR).between (kappaVal_spec hR aA).2.1.1 hka_le_w hreach_k
    exact (kappaVal_spec hR aA).2.1.2 ((laws hR).trans hRbase hRlift)

theorem Earlier.lower (H : Earlier R n t) (tp : 0 < t) :
    let m : O := ((n+1:ℕ) : O)
    let a := veblen m t
    a * (ω : O)^m + a * m + lhVal (logend t) ≤ lhVal a := by
  dsimp only
  have L := H.proper.trans (H.small.trans RnGammaZero.gamma0_lt_canonicalAnswer)
  have G := lower_dvd hR n _ ((logend_le_self t).trans_lt L) t tp H (opow_logend_dvd tp.ne')
  have B := all_eps_below_gamma0_bridge hR H.small (veblen_isEps_nat n t)
  rw [powerTail, B.1.trans B.2.1, mul_add] at G
  exact G

#print axioms Earlier.mu
#print axioms lower_dvd
#print axioms Earlier.lower

end
end LogicUnity.CrossRepo.WilkenInterval
