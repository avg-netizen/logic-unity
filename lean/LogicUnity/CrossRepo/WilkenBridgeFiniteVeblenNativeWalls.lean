import LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands
import LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowGamma0Walls
import LogicUnity.CrossRepo.WilkenBridgeBinaryVeblenWalls
import LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction
import LogicUnity.CrossRepo.DotWilkenBridgePowerCopy
import LogicUnity.CrossRepo.DotWilkenBridgeFirstBandTails
import LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
import LogicUnity.CrossRepo.WilkenLocationAgreement
import R1Calculator

/-!
# WILKEN-BRIDGE: Uniform Finite-Degree Binary Veblen Native Terminal Walls,
Exact Terminal `lh2`, and Gap-`μ` Reduction for All `φ(n + 1, t) < φ(n + 2, 0)`

Advances `ROADMAP.md` Queue #2 (**WILKEN-BRIDGE**) across every principal finite-degree
binary Veblen band `a = veblen (n + 1) t < forkBase (n + 1) = φ(n + 2, 0)` (`n : ℕ`):

1. **Unconditional uniform native terminal wall lower bound (`finite_band_native_wall_lower_of_dvd`,
   `finite_band_native_wall_lower`)**: for every `n : ℕ` and every `t < forkBase (n + 1)`
   (setting `m := ((n + 1 : ℕ) : O)` and `a := veblen m t`),
   `a * ω ^ m + a * m + lhVal (logend t) ≤ lhVal a`.
   Proved uniformly by `Ordinal.limitRecOn j` for `ω ^ j ∣ t`, using `terminal_wall_power_bounds`,
   `power_tail_succ_of_cofinal_copy` + `cofinal_opow_dvd` on same-`μ` donors `φ(m, γ) < a`,
   and `smallInterval_recurrence` at limit `j`.
   Immediate unconditional corollaries:
   - `finite_band_omega_repaired_le_native`: closes the `+ 1` gap at every `a = φ(n + 2, ω)`,
     proving `(trackingPair [] a).total = a * ω ^ (n + 2) + a * (n + 2) + 1 ≤ lhVal a`;
   - `finite_band_repaired_le_native_of_logend_lt_eps_omega_two`: proves
     `(trackingPair [] a).total ≤ lhVal a` whenever `logend t < ε_ (ω * 2)` (and whenever
     `(trackingPair [] (logend t)).total ≤ lhVal (logend t)`).

2. **Unconditional exact terminal `lh2` and limit separation (`finite_band_native_lh2_exact`,
   `finite_band_lh2_lt_lhVal_of_limit`)**: for every `n : ℕ` and every `t < forkBase (n + 1)`,
   `lh2 R (nuVal R a (muVal R a)) = a * ω ^ m + a * m`.
   Hence `lh2 R (nuVal R a (muVal R a)) < lhVal a` holds unconditionally at every limit-indexed
   `a = φ(n + 1, t) < φ(n + 2, 0)` (`IsSuccLimit t`).

3. **Exact native terminal wall recursion & full 5-way agreement conditional solely on gap `μ`-bounds
   (`finite_band_native_wall_exact_of_gapMu`, `finite_band_succ_exact_wall_of_gapMu`,
   `finite_band_full_agreement_of_gapMu`)**:
   Define `GapMuBound R n bound := ∀ β < bound, IsEps β → muVal R β = ω ^ (n + 1) → β ∈ Set.range (veblen (n + 1))`.
   By `(n + 1)`-target fork + two-seed reflection (`HasFiniteBandSeed`) and a sharp multiplicity
   bound showing no nonterminal `blockJBar R b ξ` (`ξ < ω ^ (n + 1)`) or smaller-`μ` host
   (`muVal R b < ω ^ (n + 1)`) can hold `n + 1` strictly increasing `R 2`-targets above `nuVal R b ξ`:
   - `GapMuBound R n a → lhVal a = a * ω ^ m + a * m + lhVal (logend t)`;
   - for every successor `t = s + 1 < φ(n + 2, 0)`, `GapMuBound R n a` yields unconditional full
     5-way agreement (`κ`, `μ`, full `ν`, `ExactWall`, `lh2`) and `WilkenLocation.Agreement R a`;
   - for `n = 0`, `GapMuBound R 0 a` holds unconditionally (every epsilon `< φ(2, 0)` lies in
     `Set.range (veblen 1)`), recovering the first-band exact recursion as a 3-line specialization;
   - for `n ≥ 1`, this isolates `GapMuBound R n a` as the single remaining blocker for exact native
     terminal walls on all finite-degree Veblen bands above `φ(2, 0)`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1)
open RnSerialCalibration (rows2_rows1 rows_le)
open RnCanonicalValueLimit
open RnCodedMinima (codeValue_eq_canonical codeValue_valueIs)
open DotWilkenHeight
open HeightThetaGammaZero
  (veblenShift veblenShift_zero le_veblenShift veblen_lt_gamma0_of_lt
   isSuccLimit_gamma0_local omega0_lt_gamma0_local isVeblenFixAddNat)
open DotWilkenBridgeFiniteVeblenUpper (forkBase native_mu_lt_power_below_forkBase)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le cofinal_opow_dvd)
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open DotWilkenBridgePowerTerminal (powerTail terminal_wall_power_bounds)
open DotWilkenBridgePowerCopy (power_tail_succ_of_cofinal_copy)
open DotWilkenBridgeBlockFold
open DotWilkenBridgeCellFold
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower address_grid_dvd positive_residue_rows)
open DotWilkenBridgeNativePairFold (non_initial_row1_same_address_cell)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeFullCommonNu (native_repaired_nu_entire_common_domain)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeFiniteVeblenBands (finite_band_mu_exact wilken_lambda_at_shifted_veblen)
open WilkenBridgeAllEpsBelowGamma0Walls (shifted_veblen_repaired_global_wall_exact
  shifted_veblen_repaired_wall_omega)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_add_one lastExp_zero)
open WilkenBridgeBinaryVeblenWalls (finite_veblen_native_wall_exact)
open WilkenBridgeNonEpsWallReduction (below_eps_omega_unconditional)
open WilkenLocation (ExactWall Agreement)

noncomputable section
set_option maxHeartbeats 4000000

/-! ### Section 1: Elementary `forkBase`, `veblenShift`, `logend`, and `zetaDeg` helpers -/

private theorem forkBase_lt_gamma0 (n : ℕ) : forkBase n < Γ₀ :=
  veblen_lt_gamma0_of_lt ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local)
    isSuccLimit_gamma0_local.bot_lt

private theorem forkBase_lt_answer (n : ℕ) : forkBase n < A :=
  (forkBase_lt_gamma0 n).trans RnGammaZero.gamma0_lt_canonicalAnswer

private theorem veblen_isEps_nat (n : ℕ) (t : O) :
    IsEps (veblen ((n + 1 : ℕ) : O) t) :=
  (veblen_zero_apply _).symm.trans
    (veblen_veblen_of_lt (by exact_mod_cast Nat.succ_pos n) t)

private theorem forkBase_succ_fixed (n : ℕ) :
    veblen ((n + 1 : ℕ) : O) (forkBase (n + 1)) = forkBase (n + 1) := by
  change veblen ((n + 1 : ℕ) : O) (veblen ((n + 2 : ℕ) : O) 0) = veblen ((n + 2 : ℕ) : O) 0
  exact veblen_veblen_of_lt (by exact_mod_cast Nat.lt_succ_self (n + 1)) 0

/-- Every `t < forkBase (n + 1) = φ(n + 2, 0)` satisfies `veblen (n + 1) t < forkBase (n + 1)`. -/
theorem veblen_lt_forkBase_succ (n : ℕ) {t : O} (ht : t < forkBase (n + 1)) :
    veblen ((n + 1 : ℕ) : O) t < forkBase (n + 1) :=
  ((veblen_right_strictMono ((n + 1 : ℕ) : O)) ht).trans_eq (forkBase_succ_fixed n)

/-- Every `t < forkBase (n + 1) = φ(n + 2, 0)` satisfies `t < veblen (n + 1) t`. -/
theorem lt_veblen_of_lt_forkBase_succ (n : ℕ) {t : O} (ht : t < forkBase (n + 1)) :
    t < veblen ((n + 1 : ℕ) : O) t := by
  have hle : t ≤ veblen ((n + 1 : ℕ) : O) t :=
    (isNormal_veblen ((n + 1 : ℕ) : O)).strictMono.id_le t
  refine hle.lt_of_ne fun heq => ?_
  have hmem : t ∈ Set.range (deriv (veblen ((n + 1 : ℕ) : O))) := by
    rw [mem_range_deriv (isNormal_veblen ((n + 1 : ℕ) : O))]
    exact heq.symm
  obtain ⟨ξ, hξ⟩ := hmem
  have hfb : forkBase (n + 1) = deriv (veblen ((n + 1 : ℕ) : O)) 0 := by
    change veblen ((n + 2 : ℕ) : O) 0 = deriv (veblen ((n + 1 : ℕ) : O)) 0
    rw [show ((n + 2 : ℕ) : O) = ((n + 1 : ℕ) : O) + 1 by norm_cast, veblen_add_one]
  have hge : forkBase (n + 1) ≤ t := by
    rw [hfb, ← hξ]
    exact (isNormal_deriv (veblen ((n + 1 : ℕ) : O))).monotone zero_le
  exact ht.not_ge hge

/-- Every `t < forkBase (n + 1) = φ(n + 2, 0)` is unshifted: `veblenShift (n + 1) t = t`. -/
theorem veblenShift_eq_self_of_lt_forkBase_succ (n : ℕ) {t : O} (ht : t < forkBase (n + 1)) :
    veblenShift ((n + 1 : ℕ) : O) t = t := by
  unfold veblenShift
  rw [if_neg]
  rintro ⟨β, hfix, k, rfl⟩
  have hβ : β < forkBase (n + 1) := le_self_add.trans_lt ht
  exact (lt_veblen_of_lt_forkBase_succ n hβ).ne hfix.symm

/-- For every `n : ℕ` and `t < forkBase (n + 1)`, `zetaDeg stdΩ (φ(n + 1, t)) = logend t`. -/
theorem zetaDeg_eq_logend_finite_band (n : ℕ) {t : O} (ht : t < forkBase (n + 1)) :
    zetaDeg stdΩ (veblen ((n + 1 : ℕ) : O) t) = logend t := by
  let m : O := ((n + 1 : ℕ) : O)
  have mp : (0 : O) < m := by change (0 : O) < ((n + 1 : ℕ) : O); exact_mod_cast Nat.succ_pos n
  have mΓ : m < Γ₀ := (natCast_lt_omega0 _).trans omega0_lt_gamma0_local
  have hsh : veblenShift m t = t := veblenShift_eq_self_of_lt_forkBase_succ n ht
  have haΓ : veblen m (veblenShift m t) < Γ₀ := by
    rw [hsh]
    exact (veblen_lt_forkBase_succ n ht).trans (forkBase_lt_gamma0 (n + 1))
  obtain ⟨hT0, _, hD, hE, _⟩ := wilken_lambda_at_shifted_veblen mp mΓ haΓ
  rw [hsh] at hT0 hD hE
  rw [zetaDeg_eq stdLadder hT0, hD, hE]
  split_ifs with hsup
  · rfl
  · symm
    rcases Ordinal.zero_or_succ_or_isSuccLimit t with rfl | ⟨s, rfl⟩ | hL
    · exact Wilken2021.logend_eq_zero_iff.2 (Or.inl rfl)
    · rw [Order.succ_eq_add_one]
      exact Wilken2021.logend_add_one s
    · exfalso
      apply hsup
      have hex : ∃ x < t, t < veblen m x := by
        by_contra hall
        push Not at hall
        haveI : Nonempty (Set.Iio t) := ⟨⟨0, hL.pos⟩⟩
        have hle : veblen m t ≤ t := by
          rw [(isNormal_veblen m).apply_of_isSuccLimit hL]
          exact ciSup_le fun ⟨x, hx⟩ => hall x hx
        exact (lt_veblen_of_lt_forkBase_succ n ht).not_ge hle
      obtain ⟨x, hxt, htx⟩ := hex
      have hx_lt : x < forkBase (n + 1) := hxt.trans ht
      have hshx : veblenShift m x = x := veblenShift_eq_self_of_lt_forkBase_succ n hx_lt
      have hbxΓ : veblen m (veblenShift m x) < Γ₀ := by
        rw [hshx]
        exact (veblen_lt_forkBase_succ n hx_lt).trans (forkBase_lt_gamma0 (n + 1))
      obtain ⟨hT0x, harg0x, _, _, _⟩ := wilken_lambda_at_shifted_veblen mp mΓ hbxΓ
      rw [hshx] at hT0x harg0x
      have hthx : thetaLim stdΩ 0 (stdΩ 1 * m + x) = veblen m x := by
        rw [← harg0x]
        exact (IsTheta0.spec stdLadder hT0x).2.2
      have hmem : thetaLim stdΩ 0 (stdΩ 1 * m + x) ≤ supBelow stdΩ (stdΩ 1 * m) t := by
        unfold supBelow
        exact le_csSup Ordinal.bddAbove_of_small ⟨x, hxt, rfl⟩
      exact htx.trans_le (hthx ▸ hmem)

private theorem trackingPair_empty_nat_total (k : ℕ) :
    (trackingPair [] (k : O)).total = (k : O) := by
  have kCt : (k : O) < ω₁ :=
    (natCast_lt_omega0 k).trans ((omega0_le_of_opow_self (opow_infOp (.inl rfl))).trans_lt
      (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0)))
  have hk : Wilken2021W98RecursiveEmptyScopeKappa.globalFix (k : O) kCt = ((k : O), 0) :=
    Wilken2021W99UniformFiniteKappaTail.global_nat k kCt
  rw [trackingPair, if_pos rfl, dif_pos kCt, hk]
  simp [Wilken2021W82CountableBlockKappaDepth.Pair.total]

private theorem trackingPair_empty_zero_total : (trackingPair [] (0 : O)).total = 0 := by
  simpa only [Nat.cast_zero] using trackingPair_empty_nat_total 0

/-- Exact repaired-Wilken global wall across every finite-degree band `φ(n + 1, t) < φ(n + 2, 0)`. -/
theorem finite_band_repaired_wall_logend (n : ℕ) {t : O} (ht : t < forkBase (n + 1)) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m t
    (trackingPair [] a).total =
      a * (ω : O) ^ m + a * m + (trackingPair [] (logend t)).total := by
  dsimp only
  let m : O := ((n + 1 : ℕ) : O)
  have mp : (0 : O) < m := by change (0 : O) < ((n + 1 : ℕ) : O); exact_mod_cast Nat.succ_pos n
  have mΓ : m < Γ₀ := (natCast_lt_omega0 _).trans omega0_lt_gamma0_local
  have hsh : veblenShift m t = t := veblenShift_eq_self_of_lt_forkBase_succ n ht
  have haΓ : veblen m (veblenShift m t) < Γ₀ := by
    rw [hsh]
    exact (veblen_lt_forkBase_succ n ht).trans (forkBase_lt_gamma0 (n + 1))
  have W := shifted_veblen_repaired_global_wall_exact mp mΓ haΓ
  dsimp only at W
  have hlast : lastExp m = 0 := by
    change lastExp ((n : O) + 1) = 0
    exact lastExp_add_one (n : O)
  rw [hsh, hlast, trackingPair_empty_zero_total, add_zero,
    zetaDeg_eq_logend_finite_band n ht] at W
  exact W

private theorem opow_logend_dvd {η : O} (hη : η ≠ 0) : (ω : O) ^ logend η ∣ η := by
  have hsp := lastSplit_spec hη
  rw [opow_logend hη]
  have h := dvd_add hsp.2.2.2 (dvd_refl (lastSplit η).2)
  rwa [← hsp.1] at h

private theorem dvd_pos_le {w η : O} (hη : 0 < η) (hd : w ∣ η) : w ≤ η := by
  obtain ⟨q, hq⟩ := hd
  have hqp : 0 < q := by
    by_contra! hq0
    rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hq
    exact hη.ne' hq
  exact hq ▸ Ordinal.le_mul_left w hqp

private theorem lhVal_succ_eq {R : Rows} (hR : presents (· ≤ 2) false R) {j : O} (hj : j + 1 < A) :
    lhVal (j + 1) = lhVal j + 1 := by
  have hk := kappaVal_succ hR hj
  have hle := kappaVal_le_lhVal hR hj
  apply le_antisymm
  · have hsucc := lhVal_add_opow hR (γ := j) (β := 0) (by simpa only [opow_zero] using hj)
    simpa only [opow_zero, lhVal_zero, add_zero, hk] using hsucc.le
  · exact hk.symm.trans_le hle

private theorem logend_lt_of_between_lastSplit {η γ : O} (hη : η ≠ 0)
    (hlo : (lastSplit η).1 < γ) (hhi : γ < η) : logend γ < logend η := by
  have hsp := lastSplit_spec hη
  by_cases hγ : γ = 0
  · subst hγ
    exact absurd hlo (not_lt_of_ge zero_le)
  by_contra! hle
  have hw_dvd_γ : (ω : O) ^ logend η ∣ γ :=
    dvd_trans (opow_dvd_opow_of_le hle) (opow_logend_dvd hγ)
  have hw_dvd_pre : (ω : O) ^ logend η ∣ (lastSplit η).1 := by
    rw [opow_logend hη]; exact hsp.2.2.2
  obtain ⟨q0, hq0⟩ := hw_dvd_pre
  obtain ⟨q1, hq1⟩ := hw_dvd_γ
  have hwp : 0 < (ω : O) ^ logend η := opow_pos _ omega0_pos
  have hq_lt : q0 < q1 := by
    rw [hq0, hq1] at hlo
    exact (Ordinal.isNormal_mul_right hwp).strictMono.lt_iff_lt.1 hlo
  have hη_le : η ≤ γ := by
    have hsplit : η = (lastSplit η).1 + (ω : O) ^ logend η := by
      rw [opow_logend hη]; exact hsp.1
    calc η = (lastSplit η).1 + (ω : O) ^ logend η := hsplit
      _ = (ω : O) ^ logend η * (q0 + 1) := by rw [hq0, mul_add_one]
      _ ≤ (ω : O) ^ logend η * q1 := mul_le_mul_right (Order.add_one_le_of_lt hq_lt) _
      _ = γ := hq1.symm
  exact hhi.not_ge hη_le

private theorem finite_band_mu_data {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {t : O} (ht : t < forkBase (n + 1)) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m t
    kappaVal R a = a ∧
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = (ω : O) ^ m ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    nuVal R a (muVal R a) = a * (ω : O) ^ m := by
  have hsh := veblenShift_eq_self_of_lt_forkBase_succ n ht
  have ha : veblen ((n + 1 : ℕ) : O) (veblenShift ((n + 1 : ℕ) : O) t) < forkBase (n + 1) := by
    rw [hsh]; exact veblen_lt_forkBase_succ n ht
  simpa only [hsh] using finite_band_mu_exact hR n ha

private theorem opow_nat_lt_veblen (n : ℕ) (t : O) :
    (ω : O) ^ ((n + 1 : ℕ) : O) < veblen ((n + 1 : ℕ) : O) t := by
  have E : IsEps (veblen ((n + 1 : ℕ) : O) t) := veblen_isEps_nat n t
  have hnat : ((n + 1 : ℕ) : O) < veblen ((n + 1 : ℕ) : O) t :=
    (natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self E)
  exact ((isNormal_opow one_lt_omega0).strictMono hnat).trans_eq E

/-! ### Section 2: Unconditional Uniform Native Terminal Wall Lower Bound & Exact Terminal `lh2` -/

/-- **Uniform finite-band native terminal wall lower bound by index divisibility**:
for every `n : ℕ`, `j < forkBase (n + 1)`, and `0 < t < forkBase (n + 1)` with `ω ^ j ∣ t`,
`powerTail R (φ(n + 1, t)) (n + 1) (lhVal j) ≤ lhVal (φ(n + 1, t))`. -/
theorem finite_band_native_wall_lower_of_dvd {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    ∀ j < forkBase (n + 1), ∀ t : O, 0 < t → t < forkBase (n + 1) → (ω : O) ^ j ∣ t →
      powerTail R (veblen ((n + 1 : ℕ) : O) t) ((n + 1 : ℕ) : O) (lhVal j) ≤
        lhVal (veblen ((n + 1 : ℕ) : O) t) := by
  let m : O := ((n + 1 : ℕ) : O)
  have mp : (0 : O) < m := by change (0 : O) < ((n + 1 : ℕ) : O); exact_mod_cast Nat.succ_pos n
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro _ t _ ht _
    let a := veblen m t
    have ha : a < forkBase (n + 1) := veblen_lt_forkBase_succ n ht
    have aA : a < A := ha.trans (forkBase_lt_answer (n + 1))
    have ep : IsEps a := veblen_isEps_nat n t
    have hD := finite_band_mu_data hR n ht
    have hμ : muVal R a = (ω : O) ^ m := hD.2.2.1
    have hsm : muVal R a < a := hμ.symm ▸ opow_nat_lt_veblen n t
    simpa only [powerTail, lhVal_zero, add_zero] using
      (terminal_wall_power_bounds hR aA ep mp hμ.symm hsm).1
  | add_one j ih =>
    intro hj1 t htp htf hdvd
    let a := veblen m t
    have hj : j < forkBase (n + 1) := (lt_add_one j).trans hj1
    have ha : a < forkBase (n + 1) := veblen_lt_forkBase_succ n htf
    have aA : a < A := ha.trans (forkBase_lt_answer (n + 1))
    have ep : IsEps a := veblen_isEps_nat n t
    have hD := finite_band_mu_data hR n htf
    have ka : kappaVal R a = a := hD.1
    have hμ : muVal R a = (ω : O) ^ m := hD.2.2.1
    have hsm : (ω : O) ^ m < a := opow_nat_lt_veblen n t
    have hdvd_j : (ω : O) ^ j ∣ t := dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) hdvd
    have reach : powerTail R a m (lhVal j) ≤ lhVal a := ih hj t htp htf hdvd_j
    have j_lt_t : j < t :=
      (lt_add_one j).trans_le ((right_le_opow (j + 1) one_lt_omega0).trans (dvd_pos_le htp hdvd))
    have j_lt_a : j < a := j_lt_t.trans (lt_veblen_of_lt_forkBase_succ n htf)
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
      rw [hsup] at hz
      obtain ⟨⟨δ, hδt⟩, hzδ⟩ := (Ordinal.lt_iSup_iff).1 hz
      obtain ⟨γ, hδγ, hγt, hγdvd⟩ := cofinal_opow_dvd htp hdvd δ hδt
      have hγp : 0 < γ := zero_le.trans_lt hδγ
      have hγf : γ < forkBase (n + 1) := hγt.trans htf
      have hDγ := finite_band_mu_data hR n hγf
      refine ⟨veblen m γ, hzδ.trans ((veblen_right_strictMono m) hδγ),
        (veblen_right_strictMono m) hγt, veblen_isEps_nat n γ,
        hDγ.2.2.1, ih hj γ hγp hγf hγdvd⟩
    have bc : powerTail R a m (lhVal j) + 1 < coreBound :=
      HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt
        (reach.trans_lt (lhVal_lt_coreBound aA))
    have hR1 : R 1 (kappaVal R a) (powerTail R a m (lhVal j) + 1) :=
      power_tail_succ_of_cofinal_copy hR aA ep mp hμ hsm lhj_lt_k reach cof bc
    have hle : powerTail R a m (lhVal j) + 1 ≤ lhVal a :=
      (kappaVal_spec hR aA).2.1.2 hR1
    rw [lhVal_succ_eq hR (hj1.trans (forkBase_lt_answer (n + 1)))]
    simpa only [powerTail, add_assoc] using hle
  | limit j hjlim ih =>
    intro hjf t htp htf hdvd
    let a := veblen m t
    have ha : a < forkBase (n + 1) := veblen_lt_forkBase_succ n htf
    have aA : a < A := ha.trans (forkBase_lt_answer (n + 1))
    have jA : j < A := hjf.trans (forkBase_lt_answer (n + 1))
    have ep : IsEps a := veblen_isEps_nat n t
    obtain ⟨a1, ai⟩ := admissible_epsilon ep
    have hD := finite_band_mu_data hR n htf
    have hμ : muVal R a = (ω : O) ^ m := hD.2.2.1
    have hsm : muVal R a < a := hμ.symm ▸ opow_nat_lt_veblen n t
    have j_le_t : j ≤ t :=
      (right_le_opow j one_lt_omega0).trans (dvd_pos_le htp hdvd)
    have j_lt_a : j < a := j_le_t.trans_lt (lt_veblen_of_lt_forkBase_succ n htf)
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
      have ht' : kIndex y < j := (lt_kappaVal_iff_kIndex_lt hR jA).1 hy_lt
      have ht1 : kIndex y + 1 < j := hjlim.add_one_lt ht'
      have hmem := (kIndex_eq_iff_mem_compI hR (ht'.trans jA)).1 rfl
      have hy_lt_succ : y < lhVal (kIndex y + 1) := by
        rw [lhVal_succ_eq hR (ht1.trans jA)]
        exact Order.lt_add_one_iff.2 hmem.2
      have htdvd : (ω : O) ^ (kIndex y + 1) ∣ t := dvd_trans (opow_dvd_opow_of_le ht1.le) hdvd
      have hstep := ih (kIndex y + 1) ht1 (ht1.trans hjf) t htp htf htdvd
      exact lt_irrefl _ ((hxy.symm ▸ (add_lt_add_iff_left _).2 hy_lt_succ).trans_le hstep)
    -- Step 2: lift `R 1 (kappaVal R j) (lhVal j)` via `smallInterval_recurrence`
    have hkj_pos : 0 < kappaVal R j := hjlim.pos.trans_le (le_kappaVal hR jA)
    have hkj_le_lhj : kappaVal R j ≤ lhVal j := kappaVal_le_lhVal hR jA
    have hlhj_le_ka : lhVal j ≤ kappaVal R a :=
      (lhVal_lt_kappaVal_of_lt hR j_lt_a aA).le
    have hRj : R 1 (kappaVal R j) (lhVal j) := (kappaVal_spec hR jA).2.1.1
    have hRlift : R 1 (powerTail R a m (kappaVal R j)) (powerTail R a m (lhVal j)) :=
      (smallInterval_recurrence hR a1 aA ai ((ω : O) ^ m + m) (kappaVal R j) (lhVal j)
        hkj_pos hkj_le_lhj hlhj_le_ka).1.2 hRj
    have hka_le_w : kappaVal R a ≤ powerTail R a m (kappaVal R j) :=
      (Ordinal.le_mul_left _ ((opow_pos m omega0_pos).trans_le le_self_add)).trans le_self_add
    have hRbase : R 1 (kappaVal R a) (powerTail R a m (kappaVal R j)) :=
      (laws hR).between (kappaVal_spec hR aA).2.1.1 hka_le_w hreach_k
    exact (kappaVal_spec hR aA).2.1.2 ((laws hR).trans hRbase hRlift)

/-- **Unconditional uniform finite-band native terminal wall lower bound**:
for every `n : ℕ` and every `t < forkBase (n + 1) = φ(n + 2, 0)`,
`a * ω ^ (n + 1) + a * (n + 1) + lhVal (logend t) ≤ lhVal a`. -/
theorem finite_band_native_wall_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {t : O} (ht : t < forkBase (n + 1)) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m t
    a * (ω : O) ^ m + a * m + lhVal (logend t) ≤ lhVal a := by
  dsimp only
  let m : O := ((n + 1 : ℕ) : O)
  let a := veblen m t
  have mp : (0 : O) < m := by change (0 : O) < ((n + 1 : ℕ) : O); exact_mod_cast Nat.succ_pos n
  have ha : a < forkBase (n + 1) := veblen_lt_forkBase_succ n ht
  have aA : a < A := ha.trans (forkBase_lt_answer (n + 1))
  have ep : IsEps a := veblen_isEps_nat n t
  have hD := finite_band_mu_data hR n ht
  have ka : kappaVal R a = a := hD.1
  have hμ : muVal R a = (ω : O) ^ m := hD.2.2.1
  have hsm : muVal R a < a := hμ.symm ▸ opow_nat_lt_veblen n t
  by_cases h0 : t = 0
  · subst h0
    have hlog : logend (0 : O) = 0 := Wilken2021.logend_eq_zero_iff.2 (Or.inl rfl)
    have hlow := (terminal_wall_power_bounds hR aA ep mp hμ.symm hsm).1
    simpa only [powerTail, ka, mul_add, hlog, lhVal_zero, add_zero] using hlow
  · have hstep := finite_band_native_wall_lower_of_dvd hR n (logend t)
      ((Wilken2021.logend_le_self t).trans_lt ht) t (pos_iff_ne_zero.2 h0) ht (opow_logend_dvd h0)
    change kappaVal R a * ((ω : O) ^ m + m) + lhVal (logend t) ≤ lhVal a at hstep
    rw [ka, mul_add] at hstep
    exact hstep

/-- **Unconditional exact terminal `lh2`** across every finite-degree binary Veblen band
`a = φ(n + 1, t) < φ(n + 2, 0)` (`n : ℕ`):
`lh2 R (nuVal R a (muVal R a)) = a * ω ^ (n + 1) + a * (n + 1)`. -/
theorem finite_band_native_lh2_exact {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {t : O} (ht : t < forkBase (n + 1)) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m t
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ m + a * m := by
  dsimp only
  let m : O := ((n + 1 : ℕ) : O)
  let a := veblen m t
  have mp : (0 : O) < m := by change (0 : O) < ((n + 1 : ℕ) : O); exact_mod_cast Nat.succ_pos n
  have ha : a < forkBase (n + 1) := veblen_lt_forkBase_succ n ht
  have aA : a < A := ha.trans (forkBase_lt_answer (n + 1))
  have ep : IsEps a := veblen_isEps_nat n t
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have hD := finite_band_mu_data hR n ht
  have ka : kappaVal R a = a := hD.1
  have hμ : muVal R a = (ω : O) ^ m := hD.2.2.1
  have hnu : nuVal R a (muVal R a) = a * (ω : O) ^ m := hD.2.2.2.2.2
  have hsm : muVal R a < a := hμ.symm ▸ opow_nat_lt_veblen n t
  have hbounds := terminal_wall_power_bounds hR aA ep mp hμ.symm hsm
  have hN := nuVal_mem_nuSet hR a1 aA ai (le_refl (muVal R a))
  have hlh2_spec := isLhK_two_lh2_of_mem_compI hR aA hN.1
  let top := a * (ω : O) ^ m + a * m
  have htop_le_lh : top ≤ lhVal a := by
    simpa only [powerTail, ka, mul_add, add_zero] using hbounds.1
  have htop_bar : top ∈ blockJBar R a (muVal R a) := by
    rw [blockJBar, if_neg (lt_irrefl _), hnu]
    exact ⟨le_self_add, htop_le_lh⟩
  have htop_dvd : kappaVal R a ∣ top := by
    rw [ka]; exact dvd_add (dvd_mul_right a _) (dvd_mul_right a _)
  have hR2_top : R 2 (nuVal R a (muVal R a)) top :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai le_rfl).2 ⟨htop_bar, htop_dvd⟩
  apply le_antisymm
  · have hmem : lh2 R (nuVal R a (muVal R a)) ∈ blockJBar R a (muVal R a) ∧
        kappaVal R a ∣ lh2 R (nuVal R a (muVal R a)) :=
      (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai le_rfl).1 hlh2_spec.1
    rw [ka] at hmem
    obtain ⟨q, hq⟩ := hmem.2
    have hlt_top_add : lh2 R (nuVal R a (muVal R a)) < a * ((ω : O) ^ m + m + 1) := by
      have h2 := (nuVal_le_lh2_le_lhVal hR a1 aA ai (ξ := muVal R a) le_rfl).2.1.trans_lt hbounds.2
      simpa only [powerTail, ka, mul_add_one] using h2
    rw [hq] at hlt_top_add
    have hq_lt : q < (ω : O) ^ m + m + 1 :=
      (Ordinal.isNormal_mul_right a1.pos).strictMono.lt_iff_lt.1 hlt_top_add
    have hq_le : q ≤ (ω : O) ^ m + m := Order.lt_add_one_iff.1 hq_lt
    calc lh2 R (nuVal R a (muVal R a)) = a * q := hq
      _ ≤ a * ((ω : O) ^ m + m) := mul_le_mul_right hq_le a
      _ = top := mul_add a _ _
  · exact hlh2_spec.2 top hR2_top

/-- **Unconditional strict separation `lh2 < lhVal`** at every limit-indexed
`a = φ(n + 1, t) < φ(n + 2, 0)` (`n : ℕ`, `IsSuccLimit t`). -/
theorem finite_band_lh2_lt_lhVal_of_limit {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {t : O} (ht : t < forkBase (n + 1)) (hlim : IsSuccLimit t) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m t
    lh2 R (nuVal R a (muVal R a)) < lhVal a := by
  dsimp only
  let m : O := ((n + 1 : ℕ) : O)
  let a := veblen m t
  rw [finite_band_native_lh2_exact hR n ht]
  have hlog_pos : 0 < logend t := by
    by_contra! h0
    have hz : logend t = 0 := nonpos_iff_eq_zero.1 h0
    rcases Wilken2021.logend_eq_zero_iff.1 hz with ht0 | hsucc
    · exact hlim.ne_bot ht0
    · have hsp := lastSplit_spec (hlim.ne_bot)
      rw [hsucc] at hsp
      have hcov : Order.IsSuccLimit ((lastSplit t).1 + 1) := hsp.1 ▸ hlim
      exact Order.not_isSuccLimit_succ (lastSplit t).1 (by simpa only [Order.succ_eq_add_one] using hcov)
  have hlh_pos : 0 < lhVal (logend t) :=
    hlog_pos.trans_le ((le_kappaVal hR ((Wilken2021.logend_le_self t).trans_lt ht |>.trans
      (forkBase_lt_answer (n + 1)))).trans
      (kappaVal_le_lhVal hR ((Wilken2021.logend_le_self t).trans_lt ht |>.trans
        (forkBase_lt_answer (n + 1)))))
  exact (lt_add_of_pos_right _ hlh_pos).trans_le (finite_band_native_wall_lower hR n ht)

/-- Whenever `(trackingPair [] (logend t)).total ≤ lhVal (logend t)`, the full repaired-Wilken
global wall is unconditionally `≤ lhVal a` on every finite-degree band `φ(n + 1, t) < φ(n + 2, 0)`. -/
theorem finite_band_repaired_le_native_of_logend {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {t : O} (ht : t < forkBase (n + 1))
    (hlog : (trackingPair [] (logend t)).total ≤ lhVal (logend t)) :
    (trackingPair [] (veblen ((n + 1 : ℕ) : O) t)).total ≤
      lhVal (veblen ((n + 1 : ℕ) : O) t) := by
  rw [finite_band_repaired_wall_logend n ht]
  exact (add_le_add_right hlog _).trans (finite_band_native_wall_lower hR n ht)

/-- **Closes the `+ 1` lower-bound gap at every `a = φ(n + 2, ω)` (`n : ℕ`)**:
`(trackingPair [] a).total = a * ω ^ (n + 2) + a * (n + 2) + 1 ≤ lhVal a`. -/
theorem finite_band_omega_repaired_le_native {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let m : O := ((n + 2 : ℕ) : O)
    let a := veblen m ω
    (trackingPair [] a).total = a * (ω : O) ^ m + a * m + 1 ∧
    (trackingPair [] a).total ≤ lhVal a := by
  dsimp only
  let m : O := ((n + 2 : ℕ) : O)
  have hω_lt : (ω : O) < forkBase (n + 2) := by
    have E : IsEps (forkBase (n + 2)) := veblen_isEps_nat (n + 2) 0
    exact (omega0_le_of_opow_self E).lt_of_ne fun heq => by
      have h1 : (ω : O) ^ (ω : O) = ω := by
        have := E; rw [← heq] at this; exact this
      exact ((isNormal_opow one_lt_omega0).strictMono one_lt_omega0).ne
        (by simpa only [opow_one] using h1.symm)
  have hlogω : logend (ω : O) = 1 := by
    have hsp : IsLastSplit 0 (ω : O) ω :=
      ⟨(zero_add ω).symm, by simpa only [opow_one] using isPrincipal_add_omega0_opow 1,
        omega0_pos.ne', dvd_zero _⟩
    unfold logend
    rw [if_neg omega0_pos.ne', lastSplit_eq hsp]
    nth_rw 2 [← opow_one (ω : O)]
    exact log_opow one_lt_omega0 1
  have htp1 : (trackingPair [] (1 : O)).total = 1 := by
    simpa only [Nat.cast_one] using trackingPair_empty_nat_total 1
  have hlh1 : lhVal (1 : O) = 1 := by
    have h1A : (1 : O) < A := by
      simpa only [Nat.cast_one] using RnCarlsonRecurrence.nat_lt_canonicalAnswer_two 1
    simpa only [zero_add, lhVal_zero] using lhVal_succ_eq hR (j := 0) (by simpa only [zero_add] using h1A)
  have hrep := finite_band_repaired_wall_logend (n + 1) hω_lt
  dsimp only at hrep
  rw [hlogω, htp1] at hrep
  refine ⟨hrep, finite_band_repaired_le_native_of_logend hR (n + 1) hω_lt ?_⟩
  rw [hlogω, htp1, hlh1]

/-- Unconditional repaired-to-native lower bound for every `n : ℕ` and every `t < φ(n + 2, 0)`
with `logend t < ε_ ω`. -/
theorem finite_band_repaired_le_native_of_logend_lt_eps_omega {R : Rows}
    (hR : presents (· ≤ 2) false R) (n : ℕ) {t : O} (ht : t < forkBase (n + 1))
    (hlog : logend t < ε_ ω) :
    (trackingPair [] (veblen ((n + 1 : ℕ) : O) t)).total ≤
      lhVal (veblen ((n + 1 : ℕ) : O) t) := by
  have hew := (below_eps_omega_unconditional hR hlog).2
  exact finite_band_repaired_le_native_of_logend hR n ht hew.symm.le

/-! ### Section 3: Fork + Two-Seed Reflection & Exact Finite-Band Native Terminal Walls -/

/-- Canonical positive-seed rank with explicit `p ≤ m` bound on every seed element. -/
private theorem canonical_positive_seed_rank_le {R : Rows} (hR : presents (· ≤ 2) false R)
    {m : O} (hm : m ∈ canonicalRange 2) :
    ∃ Y : Finset O, (∀ p ∈ Y, 0 < p ∧ p ≤ m) ∧
      ∀ f : O → O, SeedMap R Y f → (∀ p ∈ Y, 0 < f p) →
        ∀ t : O, (∀ p ∈ Y, f p ≤ t) → m ≤ t := by
  obtain ⟨c, hV, hE⟩ := hm
  have hW : valueIs R 2 c m := by
    rw [← hE, ← codeValue_eq_canonical hR hV]
    exact codeValue_valueIs hR hV
  obtain ⟨⟨g, hg, h1, h2⟩, hMin⟩ := hW
  let Y := (Finset.univ.image g).filter (fun x => 0 < x)
  have hgm (i : Fin (size c)) : g i ≤ m := h2 ⟨i, rfl⟩
  have hmem (i : Fin (size c)) (hp : 0 < g i) : g i ∈ Y :=
    Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, hp⟩
  refine ⟨Y, ?_, ?_⟩
  · intro p hp
    obtain ⟨hI, hpos⟩ := Finset.mem_filter.1 hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hI
    exact ⟨hpos, hgm i⟩
  · intro f hF hf0 t hft
    let g' : Fin (size c) → O := fun i => if g i = 0 then 0 else f (g i)
    have rels : ∀ i j : Fin (size c), ∀ k ≤ 2, R k (g i) (g j) → R k (g' i) (g' j) := by
      intro i j k hk H
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · have lij := (hR.1 _ _).1 H
        apply (hR.1 _ _).2
        rcases lij.lt_or_eq with Olt | Oeq
        · by_cases iz : g i = 0
          · simp only [g', if_pos iz, zero_le]
          · have ip : 0 < g i := pos_iff_ne_zero.2 iz
            simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
            exact (hF.1 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt).le
        · simp [g', Oeq]
      · have lij := (laws hR).le H
        rcases lij.lt_or_eq with Olt | Oeq
        · by_cases iz : g i = 0
          · have J : 0 < A := RnCarlsonRecurrence.nat_lt_canonicalAnswer_two 0
            have B := (kappaVal_spec hR J).2.1.2
            rw [kappaVal_zero hR, lhVal_zero] at B
            rw [iz] at H Olt
            exact (Olt.not_ge (B H)).elim
          · have ip : 0 < g i := pos_iff_ne_zero.2 iz
            simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
            exact hF.2.1 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt H
        · have I : g' i = g' j := by simp [g', Oeq]
          rw [I]; exact (laws hR).refl _
      · have lij := (laws hR).le (rows2_rows1 hR H)
        rcases lij.lt_or_eq with Olt | Oeq
        · by_cases iz : g i = 0
          · have J : 0 < A := RnCarlsonRecurrence.nat_lt_canonicalAnswer_two 0
            have B := (kappaVal_spec hR J).2.1.2
            rw [kappaVal_zero hR, lhVal_zero] at B
            rw [iz] at H Olt
            exact (Olt.not_ge (B (rows2_rows1 hR H))).elim
          · have ip : 0 < g i := pos_iff_ne_zero.2 iz
            simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
            exact hF.2.2 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt H
        · have I : g' i = g' j := by simp [g', Oeq]
          rw [I]; exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
    have hS : StrictMono g' := by
      intro i j hij
      have Olt := hg.1 hij
      by_cases iz : g i = 0
      · have jp : 0 < g j := iz ▸ Olt
        simp only [g', if_pos iz, if_neg jp.ne']
        exact hf0 _ (hmem j jp)
      · have ip : 0 < g i := pos_iff_ne_zero.2 iz
        simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
        exact hF.1 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt
    have hG' : covers R 2 c g' := ⟨hS, fun k hk i j e => rels i j k hk (hg.2 k hk i j e)⟩
    obtain ⟨i, hI⟩ := h1
    have hgmax : IsGreatest (Set.range g') (g' i) := by
      refine ⟨⟨i, rfl⟩, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact hS.monotone (hg.1.le_iff_le.1 ((hgm j).trans_eq hI.symm))
    have hB := hMin ⟨g', hG', hgmax⟩
    exact hB.trans (by
      by_cases iz : g i = 0
      · simp [g', iz]
      · simp only [g', if_neg iz]
        exact hft _ (hmem i (pos_iff_ne_zero.2 iz)))

private theorem seedMap_comp {R : Rows} {Y : Finset O} {f g : O → O}
    (hf : SeedMap R Y f)
    (hg_lt : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → g (f x) < g (f y))
    (hg1 : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → R 1 (f x) (f y) → R 1 (g (f x)) (g (f y)))
    (hg2 : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → R 2 (f x) (f y) → R 2 (g (f x)) (g (f y))) :
    SeedMap R Y (fun x => g (f x)) :=
  ⟨fun x hx y hy hxy => hg_lt x hx y hy (hf.1 x hx y hy hxy),
   fun x hx y hy hxy hr => hg1 x hx y hy (hf.1 x hx y hy hxy) (hf.2.1 x hx y hy hxy hr),
   fun x hx y hy hxy hr => hg2 x hx y hy (hf.1 x hx y hy hxy) (hf.2.2 x hx y hy hxy hr)⟩

/-- An `(n + 1)`-target fork with two seeds anchored at `u'`:
`u' < v 0 < ... < v n` with `R 2 u' (v i)`, `Y_pre` embedded inside `(u', v 0)`,
and `Y_tail` embedded above `v n` with `R 1 u' (f_tail p)`. -/
private def HasFiniteBandSeed (R : Rows) (n : ℕ) (Y_pre Y_tail : Finset O) (u' : O) : Prop :=
  ∃ v : Fin (n + 1) → O, ∃ f_pre f_tail : O → O,
    u' < v ⟨0, Nat.succ_pos n⟩ ∧
    (∀ i : Fin n, v ⟨i.val, by omega⟩ < v ⟨i.val + 1, by omega⟩) ∧
    (∀ i : Fin (n + 1), R 2 u' (v i)) ∧
    (∀ q ∈ Y_pre, u' < f_pre q ∧ f_pre q < v ⟨0, Nat.succ_pos n⟩) ∧ SeedMap R Y_pre f_pre ∧
    (∀ p ∈ Y_tail, v ⟨n, Nat.lt_succ_self n⟩ < f_tail p ∧ R 1 u' (f_tail p)) ∧
    SeedMap R Y_tail f_tail

private theorem hasFiniteBandSeed_v_mono {n : ℕ} {v : Fin (n + 1) → O}
    (hinc : ∀ i : Fin n, v ⟨i.val, by omega⟩ < v ⟨i.val + 1, by omega⟩) :
    StrictMono v := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  induction d generalizing b with
  | zero =>
    have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
    rw [hb]
    exact hinc ⟨a.val, by omega⟩
  | succ d ih =>
    have h1 := ih (b := ⟨a.val + 1 + d, by omega⟩) (by change a.val < a.val + 1 + d; omega)
      (by show a.val + 1 + d = a.val + d + 1; omega)
    have h2 : v ⟨a.val + 1 + d, by omega⟩ < v b := by
      have hval : b.val = (a.val + 1 + d) + 1 := by omega
      have hb : b = ⟨(a.val + 1 + d) + 1, by omega⟩ := Fin.ext hval
      exact (hinc ⟨a.val + 1 + d, by omega⟩).trans_eq (congrArg v hb.symm)
    exact h1.trans h2

private theorem hasFiniteBandSeed_shift_down_min1 {R : Rows} (hR : presents (· ≤ 2) false R)
    {n : ℕ} {Y_pre Y_tail : Finset O} {κ u' : O} (hMin : Min1 (R 1) κ)
    (hκu : κ < u') (hW : HasFiniteBandSeed R n Y_pre Y_tail u') :
    HasFiniteBandSeed R n Y_pre Y_tail (u' - κ) := by
  obtain ⟨v, f_pre, f_tail, huv0, hinc, h2, hpreB, hpreM, htailB, htailM⟩ := hW
  have hv_mono := hasFiniteBandSeed_v_mono hinc
  have hu_lt_vi (i : Fin (n + 1)) : u' < v i :=
    huv0.trans_le (hv_mono.monotone (Nat.zero_le _))
  have hsub (x : O) (hx : κ < x) : κ + (x - κ) = x ∧ 0 < x - κ := by
    have heq := Ordinal.add_sub_cancel_of_le hx.le
    refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_⟩
    rw [hz, add_zero] at heq
    exact hx.ne heq
  have hlt_sub {x y : O} (hx : κ < x) (hxy : x < y) : x - κ < y - κ := by
    rw [← add_lt_add_iff_left κ, (hsub x hx).1, (hsub y (hx.trans hxy)).1]
    exact hxy
  have hR1_sub {x y : O} (hx : κ < x) (hxy : x < y) (hr : R 1 x y) : R 1 (x - κ) (y - κ) := by
    have hlt := hlt_sub hx hxy
    have h := (min1_shift_iff hR hMin (hsub x hx).2 hlt.le).1.1
    rw [(hsub x hx).1, (hsub y (hx.trans hxy)).1] at h
    exact h hr
  have hR2_sub {x y : O} (hx : κ < x) (hxy : x < y) (hr : R 2 x y) : R 2 (x - κ) (y - κ) := by
    have hlt := hlt_sub hx hxy
    have h := (min1_shift_iff hR hMin (hsub x hx).2 hlt.le).2.1
    rw [(hsub x hx).1, (hsub y (hx.trans hxy)).1] at h
    exact h hr
  refine ⟨fun i => v i - κ, fun q => f_pre q - κ, fun p => f_tail p - κ,
    hlt_sub hκu huv0,
    fun i => hlt_sub (hκu.trans (hu_lt_vi ⟨i.val, by omega⟩)) (hinc i),
    fun i => hR2_sub hκu (hu_lt_vi i) (h2 i), ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨hlt_sub hκu (hpreB q hq).1, hlt_sub (hκu.trans (hpreB q hq).1) (hpreB q hq).2⟩
  · exact seedMap_comp (g := fun x => x - κ) hpreM
      (fun x hx _ _ h => hlt_sub (hκu.trans (hpreB x hx).1) h)
      (fun x hx _ _ h hr => hR1_sub (hκu.trans (hpreB x hx).1) h hr)
      (fun x hx _ _ h hr => hR2_sub (hκu.trans (hpreB x hx).1) h hr)
  · intro p hp
    have hvn := hu_lt_vi ⟨n, Nat.lt_succ_self n⟩
    exact ⟨hlt_sub (hκu.trans hvn) (htailB p hp).1,
      hR1_sub hκu (hvn.trans (htailB p hp).1) (htailB p hp).2⟩
  · exact seedMap_comp (g := fun x => x - κ) htailM
      (fun x hx _ _ h => hlt_sub ((hκu.trans (hu_lt_vi ⟨n, Nat.lt_succ_self n⟩)).trans (htailB x hx).1) h)
      (fun x hx _ _ h hr => hR1_sub ((hκu.trans (hu_lt_vi ⟨n, Nat.lt_succ_self n⟩)).trans (htailB x hx).1) h hr)
      (fun x hx _ _ h hr => hR2_sub ((hκu.trans (hu_lt_vi ⟨n, Nat.lt_succ_self n⟩)).trans (htailB x hx).1) h hr)

/-- **Sharp fork multiplicity pinning**: inside any epsilon host `b < φ(n + 2, 0)`, an
`(n + 1)`-target `R 2`-fork anchored at `u₀ = nuVal R b ξ` forces `muVal R b = ω ^ (n + 1)`,
`ξ = ω ^ (n + 1)`, `u₀ = b * ω ^ (n + 1)`, and `v i = u₀ + b * (i + 1)` for every `i`. -/
private theorem terminal_fork_pinned {R : Rows} (hR : presents (· ≤ 2) false R)
    {n : ℕ} {b ξ : O} (hb : b < forkBase (n + 1)) (hEb : IsEps b) (hξμ : ξ ≤ muVal R b)
    {v : Fin (n + 1) → O}
    (huv0 : nuVal R b ξ < v ⟨0, Nat.succ_pos n⟩)
    (hinc : ∀ i : Fin n, v ⟨i.val, by omega⟩ < v ⟨i.val + 1, by omega⟩)
    (h2 : ∀ i : Fin (n + 1), R 2 (nuVal R b ξ) (v i)) :
    let m : O := ((n + 1 : ℕ) : O)
    muVal R b = (ω : O) ^ m ∧
    ξ = (ω : O) ^ m ∧
    nuVal R b ξ = b * (ω : O) ^ m ∧
    ∀ i : Fin (n + 1), v i = b * (ω : O) ^ m + b * ((i.val + 1 : ℕ) : O) := by
  dsimp only
  let m : O := ((n + 1 : ℕ) : O)
  let u₀ := nuVal R b ξ
  have mp : (0 : O) < m := by change (0 : O) < ((n + 1 : ℕ) : O); exact_mod_cast Nat.succ_pos n
  have hbΓ : b < Γ₀ := hb.trans (forkBase_lt_gamma0 (n + 1))
  have hbA : b < A := hbΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  obtain ⟨b1, bi⟩ := admissible_epsilon hEb
  have hkb : kappaVal R b = b := (native_epsilon_fixed_through_gamma0 hR hbΓ.le hEb).1
  have hN := nuVal_mem_nuSet hR b1 hbA bi hξμ
  have hsm_b : muVal R b < b :=
    (no_self_exceeding_below_gamma0 hR b hbΓ hEb).lt_of_ne (epsilon_mu_ne_base hR hbA hEb)
  have hμ_lt : muVal R b < (ω : O) ^ ((n + 2 : ℕ) : O) :=
    native_mu_lt_power_below_forkBase hR hEb (n + 1) hb
  obtain ⟨jμ, hjμp, hjμeq⟩ := muVal_exists_opow hR hbA hEb
  have hjμ_le : jμ ≤ m := by
    have hlt : jμ < m + 1 := (opow_lt_opow_iff_right one_lt_omega0).1 (by
      rw [← hjμeq]
      simpa only [m, show ((n + 2 : ℕ) : O) = ((n + 1 : ℕ) : O) + 1 by norm_cast] using hμ_lt)
    exact Order.lt_add_one_iff.1 hlt
  have hμ_le : muVal R b ≤ (ω : O) ^ m := by
    rw [hjμeq]; exact (isNormal_opow one_lt_omega0).monotone hjμ_le
  -- Every `v i` is in `blockJBar R b ξ` and is a multiple of `b` above `u₀`
  have hv_mono := hasFiniteBandSeed_v_mono hinc
  have hu_lt_vi (i : Fin (n + 1)) : u₀ < v i :=
    huv0.trans_le (hv_mono.monotone (Nat.zero_le _))
  have hv_bar_dvd (i : Fin (n + 1)) : v i ∈ blockJBar R b ξ ∧ b ∣ v i := by
    have h := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 hbA bi hξμ).1 (h2 i)
    rwa [hkb] at h
  have hu₀_dvd : b ∣ u₀ := hkb ▸ hN.2.1
  let s (i : Fin (n + 1)) : O := slot u₀ b (v i)
  have hv_eq (i : Fin (n + 1)) : u₀ + b * s i = v i := by
    have hsp : u₀ + b * s i + rem u₀ b (v i) = v i := slot_split (x := v i) (v := u₀) (k := b) (hu_lt_vi i).le
    have hrem_dvd : b ∣ rem u₀ b (v i) := by
      have hd1 : b ∣ v i - u₀ := by
        obtain ⟨cu, hcu⟩ := hu₀_dvd
        obtain ⟨cv, hcv⟩ := (hv_bar_dvd i).2
        refine ⟨cv - cu, ?_⟩
        rw [Ordinal.mul_sub, ← hcu, ← hcv]
      have hsum : b * s i + rem u₀ b (v i) = v i - u₀ := by
        apply add_left_cancel (a := u₀)
        rw [← add_assoc, hsp, Ordinal.add_sub_cancel_of_le (hu_lt_vi i).le]
      obtain ⟨q1, hq1⟩ := hd1
      refine ⟨q1 - s i, ?_⟩
      have hle : s i ≤ q1 := by
        apply (Ordinal.isNormal_mul_right b1.pos).strictMono.le_iff_le.1
        rw [← hq1, ← hsum]
        exact le_self_add
      apply add_left_cancel (a := b * s i)
      rw [hsum, hq1, ← mul_add, Ordinal.add_sub_cancel_of_le hle]
    have hrem_lt : rem u₀ b (v i) < b := rem_lt b1.pos
    have hrem0 : rem u₀ b (v i) = 0 := by
      obtain ⟨q, hq⟩ := hrem_dvd
      rcases eq_zero_or_pos q with rfl | hqp
      · simpa using hq
      · exact absurd (hq ▸ Ordinal.le_mul_left b hqp) (not_le_of_gt hrem_lt)
    simpa only [hrem0, add_zero] using hsp
  have hs_pos : 0 < s ⟨0, Nat.succ_pos n⟩ := by
    by_contra! h0
    have hs0 : s ⟨0, Nat.succ_pos n⟩ = 0 := nonpos_iff_eq_zero.1 h0
    have := hv_eq ⟨0, Nat.succ_pos n⟩
    rw [hs0, mul_zero, add_zero] at this
    exact huv0.ne this
  have hs_mono : StrictMono s := by
    intro a c hac
    have hlt := hv_mono hac
    rw [← hv_eq a, ← hv_eq c, add_lt_add_iff_left] at hlt
    exact (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 hlt
  have hs_ge (k : ℕ) (hk : k < n + 1) : ((k + 1 : ℕ) : O) ≤ s ⟨k, hk⟩ := by
    induction k with
    | zero => simpa using Order.one_le_iff_pos.2 hs_pos
    | succ k ih =>
      have hprev := ih (by omega)
      have hlt : s ⟨k, by omega⟩ < s ⟨k + 1, hk⟩ := hs_mono (by change k < k + 1; omega)
      have h1 : ((k + 1 : ℕ) : O) + 1 ≤ s ⟨k + 1, hk⟩ :=
        Order.add_one_le_of_lt (hprev.trans_lt hlt)
      simpa only [Nat.cast_succ] using h1
  have hvn_ge : u₀ + b * m ≤ v ⟨n, Nat.lt_succ_self n⟩ := by
    rw [← hv_eq ⟨n, Nat.lt_succ_self n⟩]
    exact add_le_add_right (mul_le_mul_right (hs_ge n (Nat.lt_succ_self n)) b) u₀
  -- Rule out nonterminal `ξ < muVal R b`
  have hξ_eq : ξ = muVal R b := by
    refine hξμ.eq_or_lt.resolve_right fun hnt => ?_
    have hξ_lt_ωm : ξ < (ω : O) ^ m := hnt.trans_le hμ_le
    have hvn_bar := (hv_bar_dvd ⟨n, Nat.lt_succ_self n⟩).1
    rw [blockJBar, if_pos hnt] at hvn_bar
    have hend := nuWidth_endpoint hR hbA hEb hnt
    have hvn_lt : v ⟨n, Nat.lt_succ_self n⟩ < u₀ + nuWidth R b ξ := by
      have h2 := hvn_bar.2
      rwa [← hend] at h2
    have hw_le : nuWidth R b ξ ≤ b * m := by
      rcases eq_zero_or_pos ξ with rfl | hξp
      · rw [zero_width hR hbA hEb hnt, hkb]
        simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.2 mp) b
      · obtain ⟨σ, j, hE, hP⟩ := exists_add_opow_last ξ hξp
        have hj_lt_m : j < m := (opow_lt_opow_iff_right one_lt_omega0).1 (hP.trans_lt hξ_lt_ωm)
        have hj1_le_m : j + 1 ≤ m := Order.add_one_le_of_lt hj_lt_m
        have hj_lt_b : j < b := (right_le_opow j one_lt_omega0).trans_lt (hP.trans_lt (hnt.trans hsm_b))
        rw [nonterminal_width_of_last_power hR hbA hEb hj_lt_b hnt hE, hkb]
        exact mul_le_mul_right hj1_le_m b
    exact (hvn_ge.trans_lt hvn_lt).not_ge (add_le_add_right hw_le u₀)
  -- Rule out `muVal R b < ω ^ m`
  have hμ_eq : muVal R b = (ω : O) ^ m := by
    rw [hjμeq]
    congr 1
    refine hjμ_le.eq_or_lt.resolve_right fun hj_lt => ?_
    have hj1_le : jμ + 1 ≤ m := Order.add_one_le_of_lt hj_lt
    have hvn_le_lh : v ⟨n, Nat.lt_succ_self n⟩ ≤ lhVal b := by
      have hbar := (hv_bar_dvd ⟨n, Nat.lt_succ_self n⟩).1
      rw [blockJBar, hξ_eq, if_neg (lt_irrefl _)] at hbar
      exact hbar.2
    have hnu_b : u₀ = b * (ω : O) ^ jμ := by
      change nuVal R b ξ = b * (ω : O) ^ jμ
      rw [hξ_eq, hjμeq]
      exact (DotWilkenBridgePowerStarts.nuVal_power_exact_of_small hR hbA hEb hsm_b hjμp hjμeq.ge).trans
        (congrArg (· * _) hkb)
    have hlt_lh := (terminal_wall_power_bounds hR hbA hEb hjμp hjμeq.symm hsm_b).2
    have hlt_lh' : lhVal b < u₀ + b * (jμ + 1) := by
      rw [powerTail, hkb, mul_add] at hlt_lh
      rw [hnu_b, mul_add_one, ← add_assoc]
      exact hlt_lh
    have hle_top : u₀ + b * (jμ + 1) ≤ u₀ + b * m :=
      add_le_add_right (mul_le_mul_right hj1_le b) u₀
    exact (hvn_ge.trans_lt (hvn_le_lh.trans_lt (hlt_lh'.trans_le hle_top))).false
  have hξ_ωm : ξ = (ω : O) ^ m := hξ_eq.trans hμ_eq
  have hnu_eq : u₀ = b * (ω : O) ^ m := by
    change nuVal R b ξ = b * (ω : O) ^ m
    rw [hξ_ωm]
    exact (DotWilkenBridgePowerStarts.nuVal_power_exact_of_small hR hbA hEb hsm_b mp hμ_eq.ge).trans
      (congrArg (· * _) hkb)
  -- Pin every `s i = i + 1` via `lhVal b < u₀ + b * (m + 1)`
  have hs_top_le : s ⟨n, Nat.lt_succ_self n⟩ ≤ m := by
    have hvn_le_lh : v ⟨n, Nat.lt_succ_self n⟩ ≤ lhVal b := by
      have hbar := (hv_bar_dvd ⟨n, Nat.lt_succ_self n⟩).1
      rw [blockJBar, hξ_eq, if_neg (lt_irrefl _)] at hbar
      exact hbar.2
    have hlt_lh := (terminal_wall_power_bounds hR hbA hEb mp hμ_eq.symm hsm_b).2
    have hlt_lh' : lhVal b < u₀ + b * (m + 1) := by
      rw [powerTail, hkb, mul_add] at hlt_lh
      rw [hnu_eq, mul_add_one, ← add_assoc]
      exact hlt_lh
    have hlt_s : u₀ + b * s ⟨n, Nat.lt_succ_self n⟩ < u₀ + b * (m + 1) :=
      (hv_eq ⟨n, Nat.lt_succ_self n⟩).symm ▸ hvn_le_lh.trans_lt hlt_lh'
    exact Order.lt_add_one_iff.1 ((Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1
      ((add_lt_add_iff_left u₀).1 hlt_s))
  have hs_le (d : ℕ) (hd : d ≤ n) : s ⟨n - d, by omega⟩ ≤ ((n - d + 1 : ℕ) : O) := by
    induction d with
    | zero => simpa only [Nat.sub_zero, m] using hs_top_le
    | succ d ih =>
      have hnext := ih (by omega)
      have hlt : s ⟨n - (d + 1), by omega⟩ < s ⟨n - d, by omega⟩ :=
        hs_mono (by change n - (d + 1) < n - d; omega)
      have hlt2 : s ⟨n - (d + 1), by omega⟩ < ((n - (d + 1) + 1 : ℕ) : O) + 1 := by
        have heq : n - d + 1 = (n - (d + 1) + 1) + 1 := by omega
        rw [heq, Nat.cast_succ] at hnext
        exact hlt.trans_le hnext
      exact Order.lt_add_one_iff.1 hlt2
  refine ⟨hμ_eq, hξ_ωm, hnu_eq, fun i => ?_⟩
  have hle_i : s i ≤ ((i.val + 1 : ℕ) : O) := by
    have hi_le : i.val ≤ n := Nat.lt_succ_iff.1 i.isLt
    have h := hs_le (n - i.val) (Nat.sub_le n i.val)
    have hval : n - (n - i.val) = i.val := by omega
    have heq : (⟨n - (n - i.val), by omega⟩ : Fin (n + 1)) = i := Fin.ext hval
    have heq2 : n - (n - i.val) + 1 = i.val + 1 := by omega
    rwa [heq, heq2] at h
  have hsi : s i = ((i.val + 1 : ℕ) : O) := le_antisymm hle_i (hs_ge i.val i.isLt)
  rw [← hv_eq i, hnu_eq, hsi]

/-- **Gap `μ`-bound hypothesis** for finite Veblen degree `n`:
no epsilon ordinal `< bound` outside `Set.range (veblen (n + 1))` attains `muVal R β = ω ^ (n + 1)`.
Holds unconditionally at `n = 0` (`gapMuBound_zero`); for `n ≥ 1` this is the single remaining
blocker isolating exact native terminal walls on `[φ(n + 1, 0), φ(n + 2, 0))`. -/
def GapMuBound (R : Rows) (n : ℕ) (bound : O) : Prop :=
  ∀ β < bound, IsEps β → muVal R β = (ω : O) ^ ((n + 1 : ℕ) : O) →
    β ∈ Set.range (veblen ((n + 1 : ℕ) : O))

/-- At `n = 0`, `GapMuBound R 0 bound` holds **unconditionally** for every `bound`:
every epsilon ordinal lies in `Set.range (veblen 1)`. -/
theorem gapMuBound_zero (R : Rows) (bound : O) : GapMuBound R 0 bound := by
  intro β _ hEb _
  rw [show ((0 + 1 : ℕ) : O) = 1 by norm_num, mem_range_veblen one_ne_zero]
  intro b hb
  have eb : b = 0 := Order.lt_one_iff.mp hb
  subst b
  simpa [veblen_zero] using (show (ω : O) ^ β = β from hEb)

/-- **Exact finite-band native terminal wall recursion conditional solely on `GapMuBound`**:
for every `n : ℕ` and every `t < forkBase (n + 1) = φ(n + 2, 0)`, if `GapMuBound R n (φ(n + 1, t))`,
then `lhVal (φ(n + 1, t)) = φ(n + 1, t) * ω ^ (n + 1) + φ(n + 1, t) * (n + 1) + lhVal (logend t)`. -/
theorem finite_band_native_wall_exact_of_gapMu {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    ∀ t < forkBase (n + 1), GapMuBound R n (veblen ((n + 1 : ℕ) : O) t) →
      let m : O := ((n + 1 : ℕ) : O)
      let a := veblen m t
      lhVal a = a * (ω : O) ^ m + a * m + lhVal (logend t) := by
  let m : O := ((n + 1 : ℕ) : O)
  have mp : (0 : O) < m := by change (0 : O) < ((n + 1 : ℕ) : O); exact_mod_cast Nat.succ_pos n
  intro t
  induction t using Ordinal.lt_wf.induction with
  | h t ih =>
    intro htf hGap
    dsimp only
    let a := veblen m t
    have ha : a < forkBase (n + 1) := veblen_lt_forkBase_succ n htf
    have aA : a < A := ha.trans (forkBase_lt_answer (n + 1))
    have ep : IsEps a := veblen_isEps_nat n t
    obtain ⟨a1, ai⟩ := admissible_epsilon ep
    have hD := finite_band_mu_data hR n htf
    have ka : kappaVal R a = a := hD.1
    have hμ : muVal R a = (ω : O) ^ m := hD.2.2.1
    have hnu : nuVal R a (muVal R a) = a * (ω : O) ^ m := hD.2.2.2.2.2
    -- Lower bound is unconditional
    apply le_antisymm _ (finite_band_native_wall_lower hR n htf)
    -- Base case `t = 0`: unconditional from `WilkenBridgeBinaryVeblenWalls`
    by_cases ht0 : t = 0
    · subst ht0
      have hlog0 : logend (0 : O) = 0 := Wilken2021.logend_eq_zero_iff.2 (Or.inl rfl)
      rw [hlog0, lhVal_zero, add_zero]
      exact (finite_veblen_native_wall_exact hR n).1.le
    -- Positive `t > 0`: write `t = t₀ + ω ^ z` with `z = logend t`
    let t₀ := (lastSplit t).1
    let z := logend t
    have hsp := lastSplit_spec ht0
    have hsplit : t = t₀ + (ω : O) ^ z := by
      rw [opow_logend ht0]; exact hsp.1
    have ht₀_lt : t₀ < t := by
      rw [hsplit]; exact lt_add_of_pos_right t₀ (opow_pos z omega0_pos)
    have hz_le_t : z ≤ t := Wilken2021.logend_le_self t
    have hz_lt_a : z < a := hz_le_t.trans_lt (lt_veblen_of_lt_forkBase_succ n htf)
    have hzA : z < A := hz_lt_a.trans aA
    -- Suppose for contradiction `a * ω ^ m + a * m + lhVal z < lhVal a`
    by_contra! hbad
    let u := a * (ω : O) ^ m
    let y (i : Fin (n + 1)) : O := u + a * ((i.val + 1 : ℕ) : O)
    let v_top := y ⟨n, Nat.lt_succ_self n⟩
    have hv_top_eq : v_top = u + a * m := rfl
    -- Step 1: Canonical positive seed `Y_pre` for `lhVal (φ(m, t₀))`
    have hpre_lt_a : veblen m t₀ < a := (veblen_right_strictMono m) ht₀_lt
    have hpreA : veblen m t₀ < A := hpre_lt_a.trans aA
    have hlh_pre_lt : lhVal (veblen m t₀) < a :=
      (lhVal_lt_kappaVal_of_lt hR hpre_lt_a aA).trans_eq ka
    obtain ⟨Y_pre, hY_pre_B, hY_pre_rank⟩ :=
      canonical_positive_seed_rank_le hR (lhVal_mem hpreA)
    -- Step 2: Canonical positive seed `Y_tail` for `lhVal z` (empty when `z = 0`)
    have htail_seed : ∃ Y_tail : Finset O, (∀ p ∈ Y_tail, 0 < p ∧ p ≤ lhVal z) ∧
        (0 < z → ∀ f : O → O, SeedMap R Y_tail f → (∀ p ∈ Y_tail, 0 < f p) →
          ∀ r : O, (∀ p ∈ Y_tail, f p ≤ r) → lhVal z ≤ r) := by
      by_cases hz0 : z = 0
      · exact ⟨∅, by simp, fun hp => absurd hz0 hp.ne'⟩
      · obtain ⟨Y_tail, hB, hRank⟩ := canonical_positive_seed_rank_le hR (lhVal_mem hzA)
        exact ⟨Y_tail, hB, fun _ => hRank⟩
    obtain ⟨Y_tail, hY_tail_B, hY_tail_rank⟩ := htail_seed
    -- Step 3: Realize the fork + two-seed configuration inside `[a, lhVal a)`
    have hN := nuVal_mem_nuSet hR a1 aA ai (le_refl (muVal R a))
    have hR1_u_all : ∀ w, u ≤ w → w ≤ lhVal a → R 1 u w := by
      intro w huw hwl
      have hlh1 := isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aA ai hN.1 hN.2.1 hN.2.2
      rw [hnu] at hlh1
      exact (laws hR).between hlh1.1 huw hwl
    have hy_le_top (i : Fin (n + 1)) : y i ≤ v_top := by
      apply add_le_add_right
      apply mul_le_mul_right
      change ((i.val + 1 : ℕ) : O) ≤ ((n + 1 : ℕ) : O)
      exact_mod_cast (show i.val + 1 ≤ n + 1 by omega)
    have hv_top_lt_lh : v_top < lhVal a := le_self_add.trans_lt hbad
    have hy_bar (i : Fin (n + 1)) : y i ∈ blockJBar R a (muVal R a) := by
      rw [blockJBar, if_neg (lt_irrefl _), hnu]
      exact ⟨le_self_add, (hy_le_top i).trans hv_top_lt_lh.le⟩
    have hy_R2 (i : Fin (n + 1)) : R 2 u (y i) := by
      have h := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai le_rfl).2 ⟨hy_bar i, by
        rw [ka]; exact dvd_add (dvd_mul_right a _) (dvd_mul_right a _)⟩
      simpa only [u, hnu] using h
    have hy0_gt : u < y ⟨0, Nat.succ_pos n⟩ := by
      simpa only [y, Fin.val_mk, zero_add, Nat.cast_one, mul_one] using lt_add_of_pos_right u a1.pos
    have hy_inc (i : Fin n) : y ⟨i.val, by omega⟩ < y ⟨i.val + 1, by omega⟩ := by
      apply (add_lt_add_iff_left u).2
      apply (Ordinal.isNormal_mul_right a1.pos).strictMono
      exact_mod_cast (show i.val + 1 < (i.val + 1) + 1 by omega)
    have ha_le_u : a ≤ u := Ordinal.le_mul_left a (opow_pos m omega0_pos)
    have hlhz_lt_a : lhVal z < a := (lhVal_lt_kappaVal_of_lt hR hz_lt_a aA).trans_eq ka
    -- Reflect `Z = ({u} ∪ image y) ∪ (u + Y_pre) ∪ (v_top + Y_tail)` strictly below `a`
    let Z : Finset O :=
      ((insert u (Finset.univ.image y)) ∪ Y_pre.image (fun q => u + q)) ∪
        Y_tail.image (fun p => v_top + p)
    have hZ_band : ∀ w ∈ Z, kappaVal R a ≤ w ∧ w < lhVal a := by
      rw [ka]
      intro w hw
      rcases Finset.mem_union.1 hw with hw1 | hw2
      · rcases Finset.mem_union.1 hw1 with hw0 | hw_pre
        · rcases Finset.mem_insert.1 hw0 with rfl | hwi
          · exact ⟨ha_le_u, (hy0_gt.trans_le (hy_le_top _)).trans hv_top_lt_lh⟩
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hwi
            exact ⟨ha_le_u.trans le_self_add, (hy_le_top i).trans_lt hv_top_lt_lh⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hw_pre
          have hqB := hY_pre_B q hq
          have huq_lt : u + q < y ⟨0, Nat.succ_pos n⟩ := by
            simpa only [y, Fin.val_mk, zero_add, Nat.cast_one, mul_one] using
              (add_lt_add_iff_left u).2 (hqB.2.trans_lt hlh_pre_lt)
          exact ⟨ha_le_u.trans le_self_add,
            huq_lt.trans ((hy_le_top _).trans_lt hv_top_lt_lh)⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hw2
        have hpB := hY_tail_B p hp
        exact ⟨ha_le_u.trans (le_self_add.trans le_self_add),
          ((add_le_add_iff_left v_top).2 hpB.2).trans_lt hbad⟩
    have hpull : nativePull R (kappaVal R a) (lhVal a) (fun _ _ => True) := by
      have hclause := ((RnCoreConverse313.clauses hR (lhVal_lt_coreBound aA) (kappaVal R a)).1).1
        (kappaVal_spec hR aA).2.1.1
      exact nativePull_iff.2 ((DotWilkenHeightPure.pull_one_first hclause.1).2 hclause.2)
    obtain ⟨g, ⟨hgc, _⟩, _, hg_hi, _⟩ := hpull ∅ Z (by simp) hZ_band
    simp only [Finset.empty_union] at hgc
    have huZ : u ∈ Z :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have hyZ (i : Fin (n + 1)) : y i ∈ Z :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    have hpreZ {q : O} (hq : q ∈ Y_pre) : u + q ∈ Z :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    have htailZ {p : O} (hp : p ∈ Y_tail) : v_top + p ∈ Z :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    have hSeed_pre_at_u : SeedMap R Y_pre (fun q => u + q) := by
      refine ⟨fun x _ y' _ h => (add_lt_add_iff_left u).2 h, ?_, ?_⟩
      · intro x hx y' hy' hxy hr
        have h := (smallInterval_recurrence hR a1 aA ai ((ω : O) ^ m) x y' (hY_pre_B x hx).1 hxy.le
          (((hY_pre_B y' hy').2.trans_lt hlh_pre_lt).le.trans_eq ka.symm)).1.2 hr
        simpa only [u, ka] using h
      · intro x hx y' hy' hxy hr
        have h := (smallInterval_recurrence hR a1 aA ai ((ω : O) ^ m) x y' (hY_pre_B x hx).1 hxy.le
          (((hY_pre_B y' hy').2.trans_lt hlh_pre_lt).le.trans_eq ka.symm)).2.2 hr
        simpa only [u, ka] using h
    have hSeed_tail_at_v : SeedMap R Y_tail (fun p => v_top + p) := by
      have hv_mul : v_top = kappaVal R a * ((ω : O) ^ m + m) := by
        rw [hv_top_eq, ka, mul_add]
      refine ⟨fun x _ y' _ h => (add_lt_add_iff_left v_top).2 h, ?_, ?_⟩
      · intro x hx y' hy' hxy hr
        have h := (smallInterval_recurrence hR a1 aA ai ((ω : O) ^ m + m) x y'
          (hY_tail_B x hx).1 hxy.le
          (((hY_tail_B y' hy').2.trans_lt hlhz_lt_a).le.trans_eq ka.symm)).1.2 hr
        rwa [← hv_mul] at h
      · intro x hx y' hy' hxy hr
        have h := (smallInterval_recurrence hR a1 aA ai ((ω : O) ^ m + m) x y'
          (hY_tail_B x hx).1 hxy.le
          (((hY_tail_B y' hy').2.trans_lt hlhz_lt_a).le.trans_eq ka.symm)).2.2 hr
        rwa [← hv_mul] at h
    -- Step 4: `g u < a` witnesses `HasFiniteBandSeed R n Y_pre Y_tail (g u)`
    have hgu_lt_a : g u < a := (hg_hi u huZ).trans_eq ka
    have hgu_wit : HasFiniteBandSeed R n Y_pre Y_tail (g u) := by
      refine ⟨fun i => g (y i), fun q => g (u + q), fun p => g (v_top + p),
        hgc.1 u huZ _ (hyZ _) hy0_gt,
        fun i => hgc.1 _ (hyZ _) _ (hyZ _) (hy_inc i),
        fun i => hgc.2.2 u huZ _ (hyZ i) (hy_R2 i), ?_, ?_, ?_, ?_⟩
      · intro q hq
        have hqB := hY_pre_B q hq
        have huq_lt : u + q < y ⟨0, Nat.succ_pos n⟩ := by
          simpa only [y, Fin.val_mk, zero_add, Nat.cast_one, mul_one] using
            (add_lt_add_iff_left u).2 (hqB.2.trans_lt hlh_pre_lt)
        exact ⟨hgc.1 u huZ _ (hpreZ hq) (lt_add_of_pos_right u hqB.1),
          hgc.1 _ (hpreZ hq) _ (hyZ _) huq_lt⟩
      · exact seedMap_comp hSeed_pre_at_u
          (fun x hx y' hy' h => hgc.1 _ (hpreZ hx) _ (hpreZ hy') h)
          (fun x hx y' hy' _ hr => hgc.2.1 _ (hpreZ hx) _ (hpreZ hy') hr)
          (fun x hx y' hy' _ hr => hgc.2.2 _ (hpreZ hx) _ (hpreZ hy') hr)
      · intro p hp
        have hpB := hY_tail_B p hp
        have hvp_gt : v_top < v_top + p := lt_add_of_pos_right v_top hpB.1
        have hvp_le : v_top + p ≤ lhVal a := ((add_le_add_iff_left v_top).2 hpB.2).trans hbad.le
        exact ⟨hgc.1 _ (hyZ ⟨n, Nat.lt_succ_self n⟩) _ (htailZ hp) hvp_gt,
          hgc.2.1 u huZ _ (htailZ hp)
            (hR1_u_all (v_top + p) (le_self_add.trans hvp_gt.le) hvp_le)⟩
      · exact seedMap_comp hSeed_tail_at_v
          (fun x hx y' hy' h => hgc.1 _ (htailZ hx) _ (htailZ hy') h)
          (fun x hx y' hy' _ hr => hgc.2.1 _ (htailZ hx) _ (htailZ hy') hr)
          (fun x hx y' hy' _ hr => hgc.2.2 _ (htailZ hx) _ (htailZ hy') hr)
    -- Step 5: Take minimal `u₀` realizing `HasFiniteBandSeed R n Y_pre Y_tail`
    let S : Set O := {w : O | HasFiniteBandSeed R n Y_pre Y_tail w}
    let u₀ : O := sInf S
    have hLeast : IsLeast S u₀ := isLeast_csInf ⟨g u, hgu_wit⟩
    have hu₀_lt_a : u₀ < a := (hLeast.2 hgu_wit).trans_lt hgu_lt_a
    obtain ⟨v', f_pre, f_tail, hu₀v0, hinc', h2', hpreB', hpreM', htailB', htailM'⟩ := hLeast.1
    have hv'_mono := hasFiniteBandSeed_v_mono hinc'
    have hu₀_lt_vi (i : Fin (n + 1)) : u₀ < v' i :=
      hu₀v0.trans_le (hv'_mono.monotone (Nat.zero_le _))
    let b : O := kIndex u₀
    have hb_lt_a : b < a := (lt_kappaVal_iff_kIndex_lt hR aA).1 (ka.symm ▸ hu₀_lt_a)
    have hbA : b < A := hb_lt_a.trans aA
    have hu₀_comp : u₀ ∈ RnCarlsonRecurrence.CompI R b :=
      (kIndex_eq_iff_mem_compI hR hbA).1 rfl
    have hR1_kb_u₀ : R 1 (kappaVal R b) u₀ :=
      (laws hR).between (kappaVal_spec hR hbA).2.1.1 hu₀_comp.1 hu₀_comp.2
    have hvi_le_lhb (i : Fin (n + 1)) : v' i ≤ lhVal b :=
      (kappaVal_spec hR hbA).2.1.2 ((laws hR).trans hR1_kb_u₀ (rows2_rows1 hR (h2' i)))
    have htail_le_lhb (p : O) (hp : p ∈ Y_tail) : f_tail p ≤ lhVal b :=
      (kappaVal_spec hR hbA).2.1.2 ((laws hR).trans hR1_kb_u₀ (htailB' p hp).2)
    have hb_pos : 0 < b := by
      by_contra! hb0
      have hb0' : b = 0 := nonpos_iff_eq_zero.1 hb0
      have hv0_le := hvi_le_lhb ⟨0, Nat.succ_pos n⟩
      rw [hb0', lhVal_zero] at hv0_le
      exact (zero_le.trans_lt hu₀v0).not_ge hv0_le
    have hkb_lt_u₀ : kappaVal R b < u₀ := by
      refine hu₀_comp.1.lt_of_ne fun heq => ?_
      exact RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
        (kappaVal_spec hR hbA).1 (heq ▸ hu₀v0) (heq ▸ h2' ⟨0, Nat.succ_pos n⟩)
    -- Case A: `b` is NOT an epsilon → shift down by `kappaVal R b`
    by_cases hEb : IsEps b
    swap
    · have hlhb_lt : lhVal b < kappaVal R b + kappaVal R b := by
        by_contra! hge
        have hRdouble : R 1 (kappaVal R b) (kappaVal R b + kappaVal R b) :=
          (laws hR).between (kappaVal_spec hR hbA).2.1.1 le_self_add hge
        exact hEb ((kappaVal_rowOne_double_iff_epsilon hR hb_pos hbA).1 hRdouble)
      have hu''_lt : u₀ - kappaVal R b < u₀ := by
        have hlt_kb : u₀ - kappaVal R b < kappaVal R b := by
          rw [← add_lt_add_iff_left (kappaVal R b), Ordinal.add_sub_cancel_of_le hkb_lt_u₀.le]
          exact hu₀_comp.2.trans_lt hlhb_lt
        exact hlt_kb.trans hkb_lt_u₀
      exact hu''_lt.not_ge (hLeast.2
        (hasFiniteBandSeed_shift_down_min1 hR (kappaVal_spec hR hbA).1 hkb_lt_u₀ hLeast.1))
    -- Case B: `b` IS an epsilon (`b < a < forkBase (n + 1)`)
    have hb_fb : b < forkBase (n + 1) := hb_lt_a.trans ha
    have hbΓ : b < Γ₀ := hb_fb.trans (forkBase_lt_gamma0 (n + 1))
    have hkb : kappaVal R b = b := (native_epsilon_fixed_through_gamma0 hR hbΓ.le hEb).1
    obtain ⟨b1, bi⟩ := admissible_epsilon hEb
    have hsm_b : muVal R b < b :=
      (no_self_exceeding_below_gamma0 hR b hbΓ hEb).lt_of_ne (epsilon_mu_ne_base hR hbA hEb)
    have hlhb_lt_sq : lhVal b < b * b := by
      have h := DotWilkenBridgeSquareThreshold.lhVal_lt_kappa_mul_base_of_mu_le hR hbA hEb hsm_b.le
      rwa [hkb] at h
    -- Decompose `u₀` inside `blockJBar R b ξ`
    obtain ⟨ξ, hξμ, hu₀_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hu₀_comp
    let q := slot (nuVal R b ξ) (kappaVal R b) u₀
    let r := rem (nuVal R b ξ) (kappaVal R b) u₀
    have hr_lt : r < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
    have hu₀_addr : address R b ξ q r = u₀ := slot_split (in_bar_lower hu₀_bar)
    have hq_lt_b : q < b := by
      have hqb_le : b * q ≤ lhVal b := by
        have h1 : kappaVal R b * q ≤ address R b ξ q r := le_add_self.trans le_self_add
        rw [hkb, hu₀_addr] at h1
        exact h1.trans hu₀_comp.2
      exact (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hqb_le.trans_lt hlhb_lt_sq)
    -- Subcase B1: `0 < r` → shift down by `grid := nuVal R b ξ + kappaVal R b * q`
    by_cases hr0 : r = 0
    swap
    · have hrp : 0 < r := pos_iff_ne_zero.2 hr0
      let grid := nuVal R b ξ + kappaVal R b * q
      have hgrid_u : grid + r = u₀ := hu₀_addr
      have hsame_cell (x : O) (hx_comp : x ∈ RnCarlsonRecurrence.CompI R b) (hx_R1 : R 1 u₀ x) :
          ∃ tx < kappaVal R b, grid + tx = x := by
        obtain ⟨ζx, hζxμ, hx_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hx_comp
        let sx := slot (nuVal R b ζx) (kappaVal R b) x
        let tx := rem (nuVal R b ζx) (kappaVal R b) x
        have htx_lt : tx < kappaVal R b :=
          rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
        have hx_addr : address R b ζx sx tx = x := slot_split (in_bar_lower hx_bar)
        have hsame := non_initial_row1_same_address_cell hR hbA hEb hξμ hζxμ hq_lt_b hr_lt htx_lt
          (Or.inr hrp) (hu₀_addr.symm ▸ hu₀_bar) (hx_addr.symm ▸ hx_bar)
          (hu₀_addr.symm ▸ hx_addr.symm ▸ hx_R1)
        refine ⟨tx, htx_lt, ?_⟩
        rw [← hsame.1, ← hsame.2] at hx_addr
        exact hx_addr
      have hvi_lt_cell (i : Fin (n + 1)) : v' i < grid + kappaVal R b := by
        obtain ⟨ti, hti, heq⟩ := hsame_cell (v' i)
          ⟨hu₀_comp.1.trans (hu₀_lt_vi i).le, hvi_le_lhb i⟩ (rows2_rows1 hR (h2' i))
        exact heq ▸ (add_lt_add_iff_left grid).2 hti
      have htail_lt_cell (p : O) (hp : p ∈ Y_tail) : f_tail p < grid + kappaVal R b := by
        obtain ⟨tp, htp, heq⟩ := hsame_cell (f_tail p)
          ⟨hu₀_comp.1.trans ((hu₀_lt_vi ⟨n, Nat.lt_succ_self n⟩).trans (htailB' p hp).1).le,
            htail_le_lhb p hp⟩ (htailB' p hp).2
        exact heq ▸ (add_lt_add_iff_left grid).2 htp
      have hgrid_lt_u₀ : grid < u₀ := hgrid_u ▸ lt_add_of_pos_right grid hrp
      have hsub_grid {x : O} (hx : grid < x) (hx_lt : x < grid + kappaVal R b) :
          grid + (x - grid) = x ∧ 0 < x - grid ∧ x - grid < kappaVal R b := by
        have heq := Ordinal.add_sub_cancel_of_le hx.le
        refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_, (add_lt_add_iff_left grid).1 (heq.trans_lt hx_lt)⟩
        rw [hz, add_zero] at heq
        exact hx.ne heq
      have hlt_g {x y' : O} (hx : grid < x) (hxy : x < y') : x - grid < y' - grid := by
        rw [← add_lt_add_iff_left grid, Ordinal.add_sub_cancel_of_le hx.le,
          Ordinal.add_sub_cancel_of_le (hx.trans hxy).le]
        exact hxy
      have hR1_g {x y' : O} (hx : grid < x) (hy : y' < grid + kappaVal R b) (hxy : x < y')
          (hr : R 1 x y') : R 1 (x - grid) (y' - grid) := by
        have sx := hsub_grid hx (hxy.trans hy)
        have sy := hsub_grid (hx.trans hxy) hy
        have h := (positive_residue_rows (q := q) hR hbA hEb hξμ sx.2.1 (hlt_g hx hxy).le
          sy.2.2.le).1.1
        change R 1 (grid + (x - grid)) (grid + (y' - grid)) → R 1 (x - grid) (y' - grid) at h
        rw [sx.1, sy.1] at h
        exact h hr
      have hR2_g {x y' : O} (hx : grid < x) (hy : y' < grid + kappaVal R b) (hxy : x < y')
          (hr : R 2 x y') : R 2 (x - grid) (y' - grid) := by
        have sx := hsub_grid hx (hxy.trans hy)
        have sy := hsub_grid (hx.trans hxy) hy
        have h := (positive_residue_rows (q := q) hR hbA hEb hξμ sx.2.1 (hlt_g hx hxy).le
          sy.2.2.le).2.1
        change R 2 (grid + (x - grid)) (grid + (y' - grid)) → R 2 (x - grid) (y' - grid) at h
        rw [sx.1, sy.1] at h
        exact h hr
      have hW_r : HasFiniteBandSeed R n Y_pre Y_tail r := by
        have hr_eq : u₀ - grid = r := by rw [← hgrid_u, Ordinal.add_sub_cancel]
        rw [← hr_eq]
        refine ⟨fun i => v' i - grid, fun q' => f_pre q' - grid, fun p => f_tail p - grid,
          hlt_g hgrid_lt_u₀ hu₀v0,
          fun i => hlt_g (hgrid_lt_u₀.trans (hu₀_lt_vi ⟨i.val, by omega⟩)) (hinc' i),
          fun i => hR2_g hgrid_lt_u₀ (hvi_lt_cell i) (hu₀_lt_vi i) (h2' i), ?_, ?_, ?_, ?_⟩
        · intro q' hq'
          exact ⟨hlt_g hgrid_lt_u₀ (hpreB' q' hq').1,
            hlt_g (hgrid_lt_u₀.trans (hpreB' q' hq').1) (hpreB' q' hq').2⟩
        · exact seedMap_comp (g := fun x => x - grid) hpreM'
            (fun x hx _ _ h => hlt_g (hgrid_lt_u₀.trans (hpreB' x hx).1) h)
            (fun x hx y' hy' h hr => hR1_g (hgrid_lt_u₀.trans (hpreB' x hx).1)
              ((hpreB' y' hy').2.trans (hvi_lt_cell ⟨0, Nat.succ_pos n⟩)) h hr)
            (fun x hx y' hy' h hr => hR2_g (hgrid_lt_u₀.trans (hpreB' x hx).1)
              ((hpreB' y' hy').2.trans (hvi_lt_cell ⟨0, Nat.succ_pos n⟩)) h hr)
        · intro p hp
          have hvn := hu₀_lt_vi ⟨n, Nat.lt_succ_self n⟩
          exact ⟨hlt_g (hgrid_lt_u₀.trans hvn) (htailB' p hp).1,
            hR1_g hgrid_lt_u₀ (htail_lt_cell p hp) (hvn.trans (htailB' p hp).1) (htailB' p hp).2⟩
        · exact seedMap_comp (g := fun x => x - grid) htailM'
            (fun x hx _ _ h => hlt_g ((hgrid_lt_u₀.trans (hu₀_lt_vi ⟨n, Nat.lt_succ_self n⟩)).trans
              (htailB' x hx).1) h)
            (fun x hx y' hy' h hr => hR1_g ((hgrid_lt_u₀.trans (hu₀_lt_vi ⟨n, Nat.lt_succ_self n⟩)).trans
              (htailB' x hx).1) (htail_lt_cell y' hy') h hr)
            (fun x hx y' hy' h hr => hR2_g ((hgrid_lt_u₀.trans (hu₀_lt_vi ⟨n, Nat.lt_succ_self n⟩)).trans
              (htailB' x hx).1) (htail_lt_cell y' hy') h hr)
      exact (hr_lt.trans_le hu₀_comp.1).not_ge (hLeast.2 hW_r)
    -- Subcase B2: `r = 0` and `0 < q` → impossible since `R 2 u₀ (v' 0)` forces `b ∣ v' 0`
    by_cases hq0 : q = 0
    swap
    · have hqp : 0 < q := pos_iff_ne_zero.2 hq0
      have hv0_comp : v' ⟨0, Nat.succ_pos n⟩ ∈ RnCarlsonRecurrence.CompI R b :=
        ⟨hu₀_comp.1.trans hu₀v0.le, hvi_le_lhb ⟨0, Nat.succ_pos n⟩⟩
      obtain ⟨ζv, hζvμ, hv0_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hv0_comp
      let sv := slot (nuVal R b ζv) (kappaVal R b) (v' ⟨0, Nat.succ_pos n⟩)
      let tv := rem (nuVal R b ζv) (kappaVal R b) (v' ⟨0, Nat.succ_pos n⟩)
      have htv_lt : tv < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
      have hv0_addr : address R b ζv sv tv = v' ⟨0, Nat.succ_pos n⟩ := slot_split (in_bar_lower hv0_bar)
      have hsame_v := non_initial_row1_same_address_cell hR hbA hEb hξμ hζvμ hq_lt_b hr_lt htv_lt
        (Or.inl hqp) (hu₀_addr.symm ▸ hu₀_bar) (hv0_addr.symm ▸ hv0_bar)
        (hu₀_addr.symm ▸ hv0_addr.symm ▸ rows2_rows1 hR (h2' ⟨0, Nat.succ_pos n⟩))
      have hdvd_u₀ : kappaVal R b ∣ u₀ := by
        rw [← hu₀_addr, address, hr0, add_zero]
        exact address_grid_dvd hR hbA hEb hξμ q
      have hdvd_v0 : kappaVal R b ∣ v' ⟨0, Nat.succ_pos n⟩ :=
        dvd_of_rowTwo_dvd hR b1 hbA bi hdvd_u₀ (h2' ⟨0, Nat.succ_pos n⟩)
      have hv0_eq_u₀_add : u₀ + tv = v' ⟨0, Nat.succ_pos n⟩ := by
        have h := hv0_addr
        rw [← hsame_v.1, ← hsame_v.2] at h
        change (nuVal R b ξ + kappaVal R b * q) + tv = v' ⟨0, Nat.succ_pos n⟩ at h
        have hu₀_eq : nuVal R b ξ + kappaVal R b * q = u₀ := by
          simpa only [address, hr0, add_zero] using hu₀_addr
        rwa [hu₀_eq] at h
      have htv_dvd : kappaVal R b ∣ tv := by
        obtain ⟨c1, hc1⟩ := hdvd_u₀
        obtain ⟨c2, hc2⟩ := hdvd_v0
        have hle : c1 ≤ c2 := by
          apply (Ordinal.isNormal_mul_right (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))).strictMono.le_iff_le.1
          rw [← hc1, ← hc2]
          exact hu₀v0.le
        refine ⟨c2 - c1, ?_⟩
        apply add_left_cancel (a := u₀)
        rw [hv0_eq_u₀_add, hc1, ← mul_add, Ordinal.add_sub_cancel_of_le hle, hc2]
      obtain ⟨ct, hct⟩ := htv_dvd
      rcases eq_zero_or_pos ct with rfl | hctp
      · rw [mul_zero] at hct
        rw [hct, add_zero] at hv0_eq_u₀_add
        exact hu₀v0.ne hv0_eq_u₀_add
      · exact (hct ▸ Ordinal.le_mul_left _ hctp).not_gt htv_lt
    -- Subcase B3: `r = 0` and `q = 0` → `u₀ = nuVal R b ξ`
    have hu₀_eq_nu : u₀ = nuVal R b ξ := by
      simpa only [address, hq0, mul_zero, add_zero, hr0] using hu₀_addr.symm
    obtain ⟨hμb, hξ_ωm, hnu_b, hv'_pin⟩ := terminal_fork_pinned hR hb_fb hEb hξμ
      (hu₀_eq_nu ▸ hu₀v0) hinc' (fun i => hu₀_eq_nu ▸ h2' i)
    -- Apply `GapMuBound` to identify `b = veblen m γ` with `γ < t`
    obtain ⟨γ, hγeq⟩ := hGap b hb_lt_a hEb hμb
    have hγt : γ < t := (veblen_right_strictMono m).lt_iff_lt.1 (hγeq.trans_lt hb_lt_a)
    -- Pin `t₀ < γ` using `Y_pre` inside `(u₀, v' 0) = (b * ω ^ m, b * ω ^ m + b)`
    have hu₀_val : u₀ = b * (ω : O) ^ m := hu₀_eq_nu.trans hnu_b
    have hv'0_val : v' ⟨0, Nat.succ_pos n⟩ = u₀ + b := by
      have h := hv'_pin ⟨0, Nat.succ_pos n⟩
      dsimp only at h
      rw [zero_add, Nat.cast_one, mul_one, ← hu₀_val] at h
      exact h
    have hsub_u₀ {x : O} (hx : u₀ < x) (hx_lt : x < u₀ + b) :
        u₀ + (x - u₀) = x ∧ 0 < x - u₀ ∧ x - u₀ < b := by
      have heq := Ordinal.add_sub_cancel_of_le hx.le
      refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_, (add_lt_add_iff_left u₀).1 (heq.trans_lt hx_lt)⟩
      rw [hz, add_zero] at heq
      exact hx.ne heq
    have hlt_u₀ {x y' : O} (hx : u₀ < x) (hxy : x < y') : x - u₀ < y' - u₀ := by
      rw [← add_lt_add_iff_left u₀, Ordinal.add_sub_cancel_of_le hx.le,
        Ordinal.add_sub_cancel_of_le (hx.trans hxy).le]
      exact hxy
    have hpre_seed_sub : SeedMap R Y_pre (fun q' => f_pre q' - u₀) := by
      refine ⟨fun x hx y' hy' h => hlt_u₀ (hpreB' x hx).1 (hpreM'.1 x hx y' hy' h), ?_, ?_⟩
      · intro x hx y' hy' hxy hr
        have hlt := hpreM'.1 x hx y' hy' hxy
        have sx := hsub_u₀ (hpreB' x hx).1 (hv'0_val ▸ (hpreB' x hx).2)
        have sy := hsub_u₀ (hpreB' y' hy').1 (hv'0_val ▸ (hpreB' y' hy').2)
        have h := (smallInterval_recurrence hR b1 hbA bi ((ω : O) ^ m)
          (f_pre x - u₀) (f_pre y' - u₀) sx.2.1 (hlt_u₀ (hpreB' x hx).1 hlt).le
          (sy.2.2.le.trans_eq hkb.symm)).1.1
        rw [hkb, ← hu₀_val, sx.1, sy.1] at h
        exact h (hpreM'.2.1 x hx y' hy' hxy hr)
      · intro x hx y' hy' hxy hr
        have hlt := hpreM'.1 x hx y' hy' hxy
        have sx := hsub_u₀ (hpreB' x hx).1 (hv'0_val ▸ (hpreB' x hx).2)
        have sy := hsub_u₀ (hpreB' y' hy').1 (hv'0_val ▸ (hpreB' y' hy').2)
        have h := (smallInterval_recurrence hR b1 hbA bi ((ω : O) ^ m)
          (f_pre x - u₀) (f_pre y' - u₀) sx.2.1 (hlt_u₀ (hpreB' x hx).1 hlt).le
          (sy.2.2.le.trans_eq hkb.symm)).2.1
        rw [hkb, ← hu₀_val, sx.1, sy.1] at h
        exact h (hpreM'.2.2 x hx y' hy' hxy hr)
    have hpre_bound_b : lhVal (veblen m t₀) < b := by
      -- Since `Y_pre` is finite and every `f_pre q' - u₀ < b`, take their sup `< b`
      let sup_pre : O := Y_pre.sup (fun q' => f_pre q' - u₀)
      have hsup_lt : sup_pre < b :=
        (Finset.sup_lt_iff b1.pos).2 fun q' hq' =>
          (hsub_u₀ (hpreB' q' hq').1 (hv'0_val ▸ (hpreB' q' hq').2)).2.2
      have hrank := hY_pre_rank (fun q' => f_pre q' - u₀) hpre_seed_sub
        (fun q' hq' => (hsub_u₀ (hpreB' q' hq').1 (hv'0_val ▸ (hpreB' q' hq').2)).2.1)
        sup_pre (fun q' hq' => Finset.le_sup (f := fun q' => f_pre q' - u₀) hq')
      exact hrank.trans_lt hsup_lt
    have ht₀_lt_γ : t₀ < γ := by
      have hlt_b : veblen m t₀ < b :=
        ((le_kappaVal hR hpreA).trans (kappaVal_le_lhVal hR hpreA)).trans_lt hpre_bound_b
      rw [← hγeq] at hlt_b
      exact (veblen_right_strictMono m).lt_iff_lt.1 hlt_b
    -- Now contradict `t₀ < γ < t`!
    by_cases hz0 : z = 0
    · -- Successor case: `t = t₀ + 1`, impossible to have `t₀ < γ < t₀ + 1`!
      rw [hz0, opow_zero] at hsplit
      rw [hsplit] at hγt
      exact (Order.lt_add_one_iff.1 hγt).not_gt ht₀_lt_γ
    · -- Limit case (`0 < z`): `logend γ < z`, yet `Y_tail` forces `lhVal z ≤ lhVal (logend γ)`!
      have hzp : 0 < z := pos_iff_ne_zero.2 hz0
      have hlogγ_lt_z : logend γ < z := logend_lt_of_between_lastSplit ht0 ht₀_lt_γ hγt
      have hGap_γ : GapMuBound R n (veblen m γ) :=
        fun β hβ => hGap β (hβ.trans (hγeq.trans_lt hb_lt_a))
      have hlhb_eq : lhVal b = b * (ω : O) ^ m + b * m + lhVal (logend γ) := by
        rw [← hγeq]; exact ih γ hγt (hγt.trans htf) hGap_γ
      let vn' := v' ⟨n, Nat.lt_succ_self n⟩
      have hvn'_val : vn' = b * (ω : O) ^ m + b * m := hv'_pin ⟨n, Nat.lt_succ_self n⟩
      have hvn'_mul : vn' = b * ((ω : O) ^ m + m) := by rw [hvn'_val, mul_add]
      have hlogγ_lt_b : logend γ < b :=
        (Wilken2021.logend_le_self γ).trans_lt (hγeq ▸ lt_veblen_of_lt_forkBase_succ n (hγt.trans htf))
      have hlhγ_lt_b : lhVal (logend γ) < b :=
        (lhVal_lt_kappaVal_of_lt hR hlogγ_lt_b hbA).trans_eq hkb
      have hsub_vn' {x : O} (hx : vn' < x) (hx_le : x ≤ lhVal b) :
          vn' + (x - vn') = x ∧ 0 < x - vn' ∧ x - vn' ≤ lhVal (logend γ) := by
        have heq := Ordinal.add_sub_cancel_of_le hx.le
        refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_, ?_⟩
        · rw [hz, add_zero] at heq; exact hx.ne heq
        · apply (add_le_add_iff_left vn').1
          rw [heq, hvn'_val, ← hlhb_eq]
          exact hx_le
      have hlt_vn' {x y' : O} (hx : vn' < x) (hxy : x < y') : x - vn' < y' - vn' := by
        rw [← add_lt_add_iff_left vn', Ordinal.add_sub_cancel_of_le hx.le,
          Ordinal.add_sub_cancel_of_le (hx.trans hxy).le]
        exact hxy
      have htail_seed_sub : SeedMap R Y_tail (fun p => f_tail p - vn') := by
        refine ⟨fun x hx y' hy' h => hlt_vn' (htailB' x hx).1 (htailM'.1 x hx y' hy' h), ?_, ?_⟩
        · intro x hx y' hy' hxy hr
          have hlt := htailM'.1 x hx y' hy' hxy
          have sx := hsub_vn' (htailB' x hx).1 (htail_le_lhb x hx)
          have sy := hsub_vn' (htailB' y' hy').1 (htail_le_lhb y' hy')
          have h := (smallInterval_recurrence hR b1 hbA bi ((ω : O) ^ m + m)
            (f_tail x - vn') (f_tail y' - vn') sx.2.1 (hlt_vn' (htailB' x hx).1 hlt).le
            ((sy.2.2.trans_lt hlhγ_lt_b).le.trans_eq hkb.symm)).1.1
          rw [hkb, ← hvn'_mul, sx.1, sy.1] at h
          exact h (htailM'.2.1 x hx y' hy' hxy hr)
        · intro x hx y' hy' hxy hr
          have hlt := htailM'.1 x hx y' hy' hxy
          have sx := hsub_vn' (htailB' x hx).1 (htail_le_lhb x hx)
          have sy := hsub_vn' (htailB' y' hy').1 (htail_le_lhb y' hy')
          have h := (smallInterval_recurrence hR b1 hbA bi ((ω : O) ^ m + m)
            (f_tail x - vn') (f_tail y' - vn') sx.2.1 (hlt_vn' (htailB' x hx).1 hlt).le
            ((sy.2.2.trans_lt hlhγ_lt_b).le.trans_eq hkb.symm)).2.1
          rw [hkb, ← hvn'_mul, sx.1, sy.1] at h
          exact h (htailM'.2.2 x hx y' hy' hxy hr)
      have hlhz_le : lhVal z ≤ lhVal (logend γ) :=
        hY_tail_rank hzp (fun p => f_tail p - vn') htail_seed_sub
          (fun p hp => (hsub_vn' (htailB' p hp).1 (htail_le_lhb p hp)).2.1)
          (lhVal (logend γ))
          (fun p hp => (hsub_vn' (htailB' p hp).1 (htail_le_lhb p hp)).2.2)
      have hlhγ_lt_lhz : lhVal (logend γ) < lhVal z :=
        (lhVal_lt_kappaVal_of_lt hR hlogγ_lt_z hzA).trans_le (kappaVal_le_lhVal hR hzA)
      exact hlhγ_lt_lhz.not_ge hlhz_le

/-- **Exact wall equivalence under `GapMuBound`**:
for every `n : ℕ` and every `t < forkBase (n + 1)` assuming `GapMuBound R n (φ(n + 1, t))`,
`ExactWall (φ(n + 1, t)) ↔ ExactWall (logend t)`. -/
theorem finite_band_exact_wall_iff_of_gapMu {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {t : O} (ht : t < forkBase (n + 1))
    (hGap : GapMuBound R n (veblen ((n + 1 : ℕ) : O) t)) :
    ExactWall (veblen ((n + 1 : ℕ) : O) t) ↔ ExactWall (logend t) := by
  unfold ExactWall
  rw [finite_band_native_wall_exact_of_gapMu hR n t ht hGap,
    finite_band_repaired_wall_logend n ht]
  exact ⟨fun h => add_left_cancel h, fun h => congrArg _ h⟩

/-- **Full 5-way native / repaired-Wilken agreement under `GapMuBound` + `ExactWall (logend t)`**:
for every `n : ℕ` and every `t < forkBase (n + 1)` with `GapMuBound R n a` and `ExactWall (logend t)`:
- `kappaVal R a = fixedOps.kappa [] a = a`,
- `muVal R a = muBase 1 a = ω ^ (n + 1)`,
- `∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ`,
- `ExactWall a`,
- `lh2 R (nuVal R a (muVal R a)) = a * ω ^ (n + 1) + a * (n + 1)`,
- `WilkenLocation.Agreement R a`. -/
theorem finite_band_full_agreement_of_gapMu {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {t : O} (ht : t < forkBase (n + 1))
    (hGap : GapMuBound R n (veblen ((n + 1 : ℕ) : O) t))
    (hLog : ExactWall (logend t)) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m t
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    ExactWall a ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ m + a * m ∧
    Agreement R a := by
  dsimp only
  let m : O := ((n + 1 : ℕ) : O)
  let a := veblen m t
  have hD := finite_band_mu_data hR n ht
  have hew : ExactWall a := (finite_band_exact_wall_iff_of_gapMu hR n ht hGap).2 hLog
  have hlh2 := finite_band_native_lh2_exact hR n ht
  exact ⟨hD.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hew, hlh2,
    ⟨hD.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hew⟩⟩

/-- **Successor specialization**: for every `n : ℕ` and every successor `t = s + 1 < φ(n + 2, 0)`,
`GapMuBound R n (φ(n + 1, s + 1))` alone implies full 5-way agreement and
`lhVal a = a * ω ^ (n + 1) + a * (n + 1) = (trackingPair [] a).total = lh2 R (nuVal R a (muVal R a))`. -/
theorem finite_band_succ_full_agreement_of_gapMu {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {s : O} (hs : s + 1 < forkBase (n + 1))
    (hGap : GapMuBound R n (veblen ((n + 1 : ℕ) : O) (s + 1))) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m (s + 1)
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    ExactWall a ∧
    lhVal a = a * (ω : O) ^ m + a * m ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ m + a * m ∧
    Agreement R a := by
  dsimp only
  have hlog0 : logend (s + 1) = 0 := Wilken2021.logend_eq_zero_iff.2 (Or.inr (by
    have hsp : IsLastSplit s 1 (s + 1) := ⟨rfl, by simpa only [opow_zero] using isPrincipal_add_omega0_opow 0,
      one_ne_zero, one_dvd s⟩
    rw [lastSplit_eq hsp]))
  have hLog : ExactWall (logend (s + 1)) := by
    rw [hlog0]; unfold ExactWall; rw [lhVal_zero, trackingPair_empty_zero_total]
  have hF := finite_band_full_agreement_of_gapMu hR n hs hGap hLog
  have hlh := finite_band_native_wall_exact_of_gapMu hR n (s + 1) hs hGap
  dsimp only at hlh
  rw [hlog0, lhVal_zero, add_zero] at hlh
  exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hlh, hF.2.2.2.2.1, hF.2.2.2.2.2⟩

/-- **Specialization at `n = 0`**: `GapMuBound R 0` holds unconditionally, recovering
`lhVal (ε_ t) = ε_ t * (ω + 1) + lhVal (logend t)` for every `t < φ(2, 0)`. -/
theorem first_band_native_wall_exact_corollary {R : Rows} (hR : presents (· ≤ 2) false R)
    {t : O} (ht : t < forkBase 1) :
    lhVal (ε_ t) = ε_ t * (ω + 1) + lhVal (logend t) := by
  have h := finite_band_native_wall_exact_of_gapMu hR 0 t ht (gapMuBound_zero R _)
  dsimp only at h
  rw [show ((0 + 1 : ℕ) : O) = 1 by norm_num, HeightThetaGammaZero.veblen_one_eq_epsilon,
    opow_one, mul_one, ← mul_add_one] at h
  exact h

/-! ### Section 4: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks
open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaSq : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 .zero, by decide⟩
private def nOmegaSqEnd : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero), by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd (.oadd (.oadd .zero 1 .zero) 1 .zero) 1 .zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote :=
  ⟨.oadd (.oadd (.oadd .zero 1 .zero) 1 .zero) 1 (.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero)), by decide⟩

theorem r1calc_one_endpoint : endpoint nOne.val = nOne.val := by decide
theorem r1calc_two_endpoint : endpoint nTwo.val = nTwo.val := by decide
theorem r1calc_omega_endpoint : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_omega_interval : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1calc_omegaSq_endpoint : endpoint nOmegaSq.val = nOmegaSqEnd.val := by decide
theorem r1calc_omegaSq_interval : intervalCheck nOmegaSq nOmegaSqEnd = true := by decide
theorem r1calc_omegaPowOmega_endpoint : endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by decide
theorem r1calc_omegaPowOmega_interval : intervalCheck nOmegaPowOmega nOmegaPowOmegaEnd = true := by decide

end R1CalculatorChecks

#print axioms finite_band_native_wall_lower
#print axioms finite_band_native_lh2_exact
#print axioms finite_band_lh2_lt_lhVal_of_limit
#print axioms finite_band_omega_repaired_le_native
#print axioms finite_band_repaired_le_native_of_logend_lt_eps_omega
#print axioms finite_band_native_wall_exact_of_gapMu
#print axioms finite_band_exact_wall_iff_of_gapMu
#print axioms finite_band_full_agreement_of_gapMu
#print axioms finite_band_succ_full_agreement_of_gapMu
#print axioms first_band_native_wall_exact_corollary
#print axioms r1calc_omega_endpoint
#print axioms r1calc_omega_interval
#print axioms r1calc_omegaSq_endpoint
#print axioms r1calc_omegaPowOmega_endpoint

end
end LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls
