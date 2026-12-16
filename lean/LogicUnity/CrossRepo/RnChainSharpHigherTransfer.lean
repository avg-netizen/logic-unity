import LogicUnity.CrossRepo.RnSmallVeblenOrdinal
import LogicUnity.CrossRepo.RnSharpWilkenLandmarks
import LogicUnity.CrossRepo.RnAllRowCore313
import LogicUnity.CrossRepo.RnEncoderRawBLP
import R1Calculator

/-!
# Sharp Arbitrary-Arity `<₂`-Chain Bounds and Unconditional Higher-Order `R_n` (`n ≥ 2`) Raw-BLP Transfer

Components 3, 6 & 8 of the I-1 programme.

## Main results

1. **General `<₁`-predecessor divisibility and `Π₂`-lifted target gaps for `Chain rows d` (`svoStep d`)**:
   - `svoStep_dvd_rowOne_pred`: for every `d : ℕ`, every `(d + 2)`-point `<₂`-chain `Chain rows d c b`,
     and every `y ≤ c` with `rows 1 y c`, `svoStep d ∣ y`.
   - `svoStep_target_add_le`: for every `d : ℕ`, `Chain rows d c b`, every `b'` with `rows 2 c b'`,
     and every `y < b'`, `y + svoStep d ≤ b'`.
   - `chain_sharp_source_le`, `chain_sharp_mid_le`, `chain_sharp_top_le`: for `d ≥ 1`, every
     `Chain rows (d + 1) c b` with intermediate vertex `m` (`Chain rows d c m ∧ m <₂ b`) satisfies
     `svoStep (d + 1) * ω^ω ≤ c`, `svoStep (d + 1) * (ω^ω + ω) ≤ m`, and
     `svoStep (d + 1) * (ω^ω + ω) + svoStep (d + 1) ≤ b`.
   - `chainValue_sharp_lower_bound`: for every `d : ℕ`, along the full `(d + 3)`-point `<₂`-chain
     `chainCode (d + 3)`,
     `svoStep (d + 1) * (ω^ω + ω * (d + 1)) + svoStep (d + 1) ≤ chainValue (d + 3)`.

2. **Sharp multiplicative & additive lower bound for `chain2Code` (`0 <₂ 1 <₂ 2`) at `φ(ω, 0, 0)`**:
   - `phiOmega00_dvd_rowOne_pred`: `phiOmega00 ∣ y` for all `y ≤ c` with `rows 1 y c`.
   - `phiOmega00_target_add_le`: `y + phiOmega00 ≤ b'` for all `b'` with `rows 2 c b'` and `y < b'`.
   - `chain2Value_sharp_lower_bound`:
     `phiOmega00 * (ω^ω + ω) + phiOmega00 ≤ chainValue 3` unconditionally.

3. **Unconditional higher-order `R_n` (`n ≥ 2`) initial-segment embedding and strict separation (`n ≥ 3`)**:
   - `canonicalRange_two_subset`: for every `n ≥ 2`, `canonicalRange 2 ⊆ canonicalRange n`.
   - `canonicalRange_two_eq_lt_coreBound`: for every `n ≥ 2`,
     `canonicalRange 2 = {v ∈ canonicalRange n | v < coreBound}` (exact initial segment).
   - `valueIndex_lift_eq`: for every `n ≥ 2` and `v : canonicalRange 2`,
     `valueIndex (liftCanon n hn v) = valueIndex v`.
   - `canonicalAnswer_two_le`: `canonicalAnswer 2 ≤ canonicalAnswer n` for all `n ≥ 2`, hence
     `smallVeblenOrdinal ≤ canonicalAnswer n` for all `n ≥ 2`.
   - `canonicalAnswer_two_lt_of_three_le`: for every `n ≥ 3`, `canonicalAnswer 2 < canonicalAnswer n`
     strictly (witnessed by the 2-point `<₃`-pair `row3PairCode n`), hence
     **`smallVeblenOrdinal < canonicalAnswer n`** unconditionally for all `n ≥ 3`!

4. **Unconditional `Roots` → `R_n` raw-BLP bridge (`n ≥ 2`) and `copyWithChild` encoding (`n ≥ 3`)**:
   - `exists_strictMono_roots_of_two_le`: discharges `RnEncoderRawBLP.exists_strictMono_roots_iff n`
     unconditionally for all `n ≥ 2` (`rootsEncoderN`, `rootsEncoderN_hasValueRaw`,
     `rootsEncoderN_surj_lt_svo`, `cmp4_eq_compare_inF4EncoderN`).
   - `existsUnique_hasValueRaw_copyWithChild_of_three_le`: for every `n ≥ 3`,
     `∃! v : canonicalRange n, HasValueRaw n LogicUnity.Lanes.AstraA.copyWithChild v`
     unconditionally, with `valueIndex v = smallVeblenOrdinal`.

5. **Concrete `< ε₀` shadow corroboration** via `R1Calculator.endpoint` and
   `R1Calculator.intervalCheck` (`by decide`).
-/

namespace LogicUnity.CrossRepo.RnChainSharpHigherTransfer

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal candidate_eq_smallVeblenOrdinal)
open LogicUnity.CrossRepo.FiniteArityVeblen (svoStep svo_eq_iSup one_lt_svoStep svoStep_mono)
open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainCode chainCode_size chainCode_first
  chainCode_second chainCode_pattern chainValue chainValue_mem chainCanon chainValue_spec
  rowTwo_trans)
open LogicUnity.CrossRepo.RnTernaryVeblen (phiOmega00 omega0_opow_phiOmega00 phiOmega00_eq_iSup
  chain2_P sec sec_dvd_P sec_normal sec_pos tveb omega0_opow_tveb F F_normal F_pos
  isSuccLimit_of_rowTwo_left)
open LogicUnity.CrossRepo.RnSmallVeblenOrdinal (Chain Chain.lt Chain.rowTwo Chain_refl2_prev
  omega0_opow_svoStep svoStep_eq_sec svoStep_succ_eq_iSup iterZero iterZero_cofinal val_iterZero
  iterSvo iterSvo_cofinal val_iterSvo_ge Refl_iter_lt smallVeblenOrdinal_le_canonicalAnswer)
open LogicUnity.CrossRepo.RnSharpWilkenLandmarks (forkPos_mul_opow_le
  p3_reflect_rowTwo_below rowTwo_reflect_rowOne_pred)
open LogicUnity.CrossRepo.RnCanonicalValueLimit (valueIndex valueIndex_lt_iff valueIndex_le_iff
  valueIndex_lt_answer valueIndex_surjective_below)
open LogicUnity.CrossRepo.RnEncoderRawBLP (HasValueRaw rawEncoder rawEncoder_hasValueRaw
  valueIndex_rawEncoder exists_hasValueRaw_iff exists_strictMono_roots_iff
  roots_val_lt_svo)
open scoped Ordinal

variable {rows : Rows}

/-! ### 1. Ordinal step helpers, `<₁`-predecessor divisibility, `Π₂`-lifted target gaps, and sharp bounds for `Chain rows d` -/

private theorem add_opow_le_of_cofinal {γ b : Ord} (hγ : Order.IsSuccLimit γ)
    (hcof : ∀ β < γ, ∀ u < b, ∃ x < b, u < x ∧ (ω : Ord) ^ β ∣ x) :
    ∀ u < b, u + (ω : Ord) ^ γ ≤ b := by
  intro u hu
  have h1 : u + (ω : Ord) ^ γ ≤ b := by
    have hnorm : Order.IsNormal (fun ξ : Ord => u + (ω : Ord) ^ ξ) :=
      (Ordinal.isNormal_add_right u).comp (Ordinal.isNormal_opow one_lt_omega0)
    refine (Order.isNormal_iff.1 hnorm).2 γ hγ b fun β hβ => ?_
    obtain ⟨x, hxb, hux, hdvd⟩ := hcof β hβ u hu
    obtain ⟨q, hq⟩ := hdvd
    have hdiv_lt : u < (ω : Ord) ^ β * q := hq ▸ hux
    have hpow_pos : (0 : Ord) < (ω : Ord) ^ β := Ordinal.opow_pos _ omega0_pos
    let r := u / (ω : Ord) ^ β
    have hr_lt : r < q := by
      by_contra hge
      exact hdiv_lt.not_ge ((mul_le_mul_right (not_lt.1 hge) _).trans (Ordinal.mul_div_le u _))
    have hrem : u % (ω : Ord) ^ β < (ω : Ord) ^ β := Ordinal.mod_lt u hpow_pos.ne'
    have hprinc : u % (ω : Ord) ^ β + (ω : Ord) ^ β = (ω : Ord) ^ β := by
      rcases eq_zero_or_pos β with rfl | hβpos
      · simp only [opow_zero] at hrem ⊢
        rw [Order.lt_one_iff.1 hrem, zero_add]
      · refine le_antisymm ?_ le_add_self
        have hlim : Order.IsSuccLimit ((ω : Ord) ^ β) :=
          Ordinal.isSuccLimit_opow_left isSuccLimit_omega0 hβpos.ne'
        exact (Order.isNormal_iff.1 (Ordinal.isNormal_add_right (u % (ω : Ord) ^ β))).2 _ hlim _
          fun y hy => (Ordinal.isPrincipal_add_omega0_opow β hrem hy).le
    have hadd : u + (ω : Ord) ^ β = (ω : Ord) ^ β * (r + 1) := by
      calc u + (ω : Ord) ^ β
          = (ω : Ord) ^ β * r + (u % (ω : Ord) ^ β + (ω : Ord) ^ β) := by
            rw [← add_assoc, Ordinal.div_add_mod]
        _ = (ω : Ord) ^ β * r + (ω : Ord) ^ β := by rw [hprinc]
        _ = (ω : Ord) ^ β * (r + 1) := by rw [mul_add, mul_one]
    exact (hadd.le.trans (mul_le_mul_right (Order.add_one_le_of_lt hr_lt) _)).trans (hq ▸ hxb.le)
  exact h1

private theorem add_mul_omega0_le_of_step {P : Ord → Prop} {α u b : Ord}
    (hu : u < b) (hPu : P u)
    (hstep : ∀ v < b, P v → ∃ w < b, P w ∧ v + α ≤ w) :
    u + α * ω ≤ b := by
  have hiter : ∀ n : ℕ, ∃ w < b, P w ∧ u + α * (n : Ord) ≤ w := by
    intro n
    induction n with
    | zero => exact ⟨u, hu, hPu, by simp⟩
    | succ n ih =>
      obtain ⟨w, hwb, hPw, hle⟩ := ih
      obtain ⟨w', hw'b, hPw', hstep'⟩ := hstep w hwb hPw
      refine ⟨w', hw'b, hPw', ?_⟩
      calc u + α * ((n + 1 : ℕ) : Ord)
          = (u + α * (n : Ord)) + α := by rw [Nat.cast_succ, mul_add, mul_one, add_assoc]
        _ ≤ w + α := add_le_add hle le_rfl
        _ ≤ w' := hstep'
  have hlim : α * ω = ⨆ n : ℕ, α * (n : Ord) := by
    rw [← Ordinal.iSup_natCast, Ordinal.mul_iSup]
  rw [hlim, Ordinal.add_iSup]
  refine ciSup_le fun n => ?_
  obtain ⟨w, hwb, _, hle⟩ := hiter n
  exact hle.trans hwb.le

private theorem mul_opow_omega0_le_of_nat {α c : Ord} (hα : 0 < α)
    (hnat : ∀ n : ℕ, α * (ω : Ord) ^ ((n + 1 : ℕ) : Ord) ≤ c) :
    α * (ω : Ord) ^ ω ≤ c := by
  have hnorm : Order.IsNormal (fun ξ : Ord => α * (ω : Ord) ^ ξ) :=
    (Ordinal.isNormal_mul_right hα).comp (Ordinal.isNormal_opow one_lt_omega0)
  refine (Order.isNormal_iff.1 hnorm).2 ω isSuccLimit_omega0 c fun β hβ => ?_
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
  exact (mul_le_mul_right
    (Ordinal.opow_le_opow_right omega0_pos (by exact_mod_cast Nat.le_succ n)) α).trans (hnat n)

private theorem exists_forkPos_below (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) :
    ∀ n : ℕ, ∃ bn < b, RnVeblenOmega.ForkPos rows n c bn
  | 0 => by
    obtain ⟨b', hb'b, hcb', h2cb'⟩ := p3_reflect_rowTwo_below hR hcb hbd h2cb h1bd hcb
    exact ⟨b', hb'b, hcb', h2cb'⟩
  | n + 1 => by
    obtain ⟨bn, hbnb, hfn⟩ := exists_forkPos_below hR hcb hbd h2cb h1bd n
    obtain ⟨b', hb'b, hbnb', h2cb'⟩ := p3_reflect_rowTwo_below hR hcb hbd h2cb h1bd hbnb
    exact ⟨b', hb'b, ⟨bn, hfn, hbnb'⟩, h2cb'⟩

private theorem isSuccLimit_svoStep (d : ℕ) : Order.IsSuccLimit (svoStep d) := by
  have h1 : (1 : Ord) < svoStep d := one_lt_svoStep d
  have h0 : 0 < svoStep d := zero_lt_one.trans h1
  rw [← omega0_opow_svoStep d]
  exact Ordinal.isSuccLimit_opow_left isSuccLimit_omega0 h0.ne'

private theorem svoStep_zero_eq_iSup :
    svoStep 0 = ⨆ n : ℕ, F^[n] 0 := by
  rw [svoStep_eq_sec 0]
  change veblenWith F 1 0 = ⨆ n : ℕ, F^[n] 0
  rw [show (1 : Ord) = 0 + 1 by simp, veblenWith_add_one F_normal, veblenWith_zero,
    deriv_zero_right]
  exact le_antisymm (nfp_le fun n => le_ciSup bddAbove_of_small n)
    (ciSup_le fun n => le_of_forall_lt fun x hx => lt_nfp_iff.2 ⟨n, hx⟩)

/-- Helper: given a `FTm` witness `t` cofinally below `c` and `c <₂ m`, the strengthened
existential `∃ x, u < x ∧ Cov rows t x z ∧ rows 1 x z` holds cofinally below `c`. -/
private theorem cov_rowOne_cofinal_of_cov (hR : presents (· ≤ 2) false rows)
    {c m : Ord} (hcm : c < m) (h2cm : rows 2 c m)
    {t : RnSmallVeblenOrdinal.FTm}
    (hcof : ∀ u < c, ∃ z < c, RnSmallVeblenOrdinal.Cov rows t u z) :
    ∀ u < c, ∃ z < c, ∃ x, u < x ∧ RnSmallVeblenOrdinal.Cov rows t x z ∧ rows 1 x z := by
  have h1cm : rows 1 c m := rowOne_of_rowTwo hR h2cm
  obtain ⟨z₀, hz₀m, hCz₀⟩ := (RnSmallVeblenOrdinal.Cov.ex t).lift hR h2cm hcof c hcm
  have h1cz₀ : rows 1 c z₀ :=
    rowOne_between hR (by decide) (RnSmallVeblenOrdinal.Cov.le t hCz₀) hz₀m.le h1cm
  have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ (RnSmallVeblenOrdinal.Cov rows t x z ∧ rows 1 x z)) :=
    Ex.lt.comp ((RnSmallVeblenOrdinal.Cov.ex t).guard (by decide)) (fun _ _ h => h.1.le)
  intro u hu
  exact hΦ.reflect hR h1cm hu ⟨z₀, hz₀m, c, hu, hCz₀, h1cz₀⟩

/-- **General `<₁`-predecessor divisibility for `(d + 2)`-point `<₂`-chains:**
if `Chain rows d c b` and `y ≤ c` with `rows 1 y c`, then `svoStep d ∣ y`. -/
theorem svoStep_dvd_rowOne_pred (hR : presents (· ≤ 2) false rows) :
    ∀ (d : ℕ) {c b y : Ord}, Chain rows d c b → y ≤ c → rows 1 y c → svoStep d ∣ y
  | 0, c, b, y, hCh, hyc, h1yc => by
    rw [← omega0_opow_svoStep 0]
    refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
    rw [svoStep_zero_eq_iSup] at hβ
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hβ
    have ⟨hcb, h2cb⟩ := hCh
    have h1cb : rows 1 c b := rowOne_of_rowTwo hR h2cb
    have h1yb : rows 1 y b := presented_row_trans hR (by decide) h1yc h1cb
    obtain ⟨z₀, hz₀b, hCz₀⟩ :=
      (RnSmallVeblenOrdinal.Cov.ex (iterZero n)).lift hR h2cb (iterZero_cofinal hR hCh n) c hcb
    have h1cz₀ : rows 1 c z₀ :=
      rowOne_between hR (by decide) (RnSmallVeblenOrdinal.Cov.le _ hCz₀) hz₀b.le h1cb
    have hΦ : Ex rows (fun w z =>
        ∃ x, w < x ∧ (RnSmallVeblenOrdinal.Cov rows (iterZero n) x z ∧ rows 1 x z)) :=
      Ex.lt.comp ((RnSmallVeblenOrdinal.Cov.ex (iterZero n)).guard (by decide)) (fun _ _ h => h.1.le)
    obtain ⟨z', hz'y, x', hux', hCx', h1x'⟩ :=
      hΦ.reflect hR h1yb hu ⟨z₀, hz₀b, c, hu.trans_le hyc, hCz₀, h1cz₀⟩
    have hdiv : (ω : Ord) ^ RnSmallVeblenOrdinal.val (iterZero n) ∣ x' :=
      RnSmallVeblenOrdinal.rank hR (iterZero n) hCx' h1x'
    have hle : β ≤ RnSmallVeblenOrdinal.val (iterZero n) := by
      rw [val_iterZero]; exact hn.le
    exact ⟨x', hux', (RnSmallVeblenOrdinal.Cov.le _ hCx').trans_lt hz'y,
      (opow_dvd_opow ω hle).trans hdiv⟩
  | d + 1, c, b, y, hCh, hyc, h1yc => by
    obtain ⟨m, _, hR2⟩ := Chain_refl2_prev hR hCh
    rw [← omega0_opow_svoStep (d + 1)]
    refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
    rw [svoStep_succ_eq_iSup d] at hβ
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hβ
    have hcm : c < m := Refl_iter_lt Chain.lt 2 hR2
    have h2cm : rows 2 c m := hR2.2
    have h1cm : rows 1 c m := rowOne_of_rowTwo hR h2cm
    have h1ym : rows 1 y m := presented_row_trans hR (by decide) h1yc h1cm
    obtain ⟨z₀, hz₀m, hCz₀⟩ :=
      (RnSmallVeblenOrdinal.Cov.ex (iterSvo d n)).lift hR h2cm (iterSvo_cofinal hR hR2 n) c hcm
    have h1cz₀ : rows 1 c z₀ :=
      rowOne_between hR (by decide) (RnSmallVeblenOrdinal.Cov.le _ hCz₀) hz₀m.le h1cm
    have hΦ : Ex rows (fun w z =>
        ∃ x, w < x ∧ (RnSmallVeblenOrdinal.Cov rows (iterSvo d n) x z ∧ rows 1 x z)) :=
      Ex.lt.comp ((RnSmallVeblenOrdinal.Cov.ex (iterSvo d n)).guard (by decide)) (fun _ _ h => h.1.le)
    obtain ⟨z', hz'y, x', hux', hCx', h1x'⟩ :=
      hΦ.reflect hR h1ym hu ⟨z₀, hz₀m, c, hu.trans_le hyc, hCz₀, h1cz₀⟩
    have hdiv : (ω : Ord) ^ RnSmallVeblenOrdinal.val (iterSvo d n) ∣ x' :=
      RnSmallVeblenOrdinal.rank hR (iterSvo d n) hCx' h1x'
    have hle : β ≤ RnSmallVeblenOrdinal.val (iterSvo d n) :=
      hn.le.trans (val_iterSvo_ge d n)
    exact ⟨x', hux', (RnSmallVeblenOrdinal.Cov.le _ hCx').trans_lt hz'y,
      (opow_dvd_opow ω hle).trans hdiv⟩

/-- **`Π₂`-lifted target gap for `(d + 2)`-point `<₂`-chains:**
if `Chain rows d c b`, then for ANY `b'` with `rows 2 c b'` and ANY `y < b'`,
`y + svoStep d ≤ b'`. -/
theorem svoStep_target_add_le (hR : presents (· ≤ 2) false rows) :
    ∀ (d : ℕ) {c b b' : Ord}, Chain rows d c b → rows 2 c b' →
      ∀ y < b', y + svoStep d ≤ b'
  | 0, c, b, b', hCh, h2cb' => by
    rw [← omega0_opow_svoStep 0]
    refine add_opow_le_of_cofinal (isSuccLimit_svoStep 0) fun β hβ => ?_
    rw [svoStep_zero_eq_iSup] at hβ
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hβ
    have hΦ : Ex rows (fun w z =>
        ∃ x, w < x ∧ (RnSmallVeblenOrdinal.Cov rows (iterZero n) x z ∧ rows 1 x z)) :=
      Ex.lt.comp ((RnSmallVeblenOrdinal.Cov.ex (iterZero n)).guard (by decide)) (fun _ _ h => h.1.le)
    have hc_cof := cov_rowOne_cofinal_of_cov hR hCh.1 hCh.2 (iterZero_cofinal hR hCh n)
    have hb'_cof := hΦ.lift hR h2cb' hc_cof
    intro u hu
    obtain ⟨z, hzb', x, hux, hCx, h1x⟩ := hb'_cof u hu
    have hdiv : (ω : Ord) ^ RnSmallVeblenOrdinal.val (iterZero n) ∣ x :=
      RnSmallVeblenOrdinal.rank hR (iterZero n) hCx h1x
    have hle : β ≤ RnSmallVeblenOrdinal.val (iterZero n) := by
      rw [val_iterZero]; exact hn.le
    exact ⟨x, (RnSmallVeblenOrdinal.Cov.le _ hCx).trans_lt hzb', hux,
      (opow_dvd_opow ω hle).trans hdiv⟩
  | d + 1, c, b, b', hCh, h2cb' => by
    obtain ⟨m, _, hR2⟩ := Chain_refl2_prev hR hCh
    rw [← omega0_opow_svoStep (d + 1)]
    refine add_opow_le_of_cofinal (isSuccLimit_svoStep (d + 1)) fun β hβ => ?_
    rw [svoStep_succ_eq_iSup d] at hβ
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hβ
    have hcm : c < m := Refl_iter_lt Chain.lt 2 hR2
    have h2cm : rows 2 c m := hR2.2
    have hΦ : Ex rows (fun w z =>
        ∃ x, w < x ∧ (RnSmallVeblenOrdinal.Cov rows (iterSvo d n) x z ∧ rows 1 x z)) :=
      Ex.lt.comp ((RnSmallVeblenOrdinal.Cov.ex (iterSvo d n)).guard (by decide)) (fun _ _ h => h.1.le)
    have hc_cof := cov_rowOne_cofinal_of_cov hR hcm h2cm (iterSvo_cofinal hR hR2 n)
    have hb'_cof := hΦ.lift hR h2cb' hc_cof
    intro u hu
    obtain ⟨z, hzb', x, hux, hCx, h1x⟩ := hb'_cof u hu
    have hdiv : (ω : Ord) ^ RnSmallVeblenOrdinal.val (iterSvo d n) ∣ x :=
      RnSmallVeblenOrdinal.rank hR (iterSvo d n) hCx h1x
    have hle : β ≤ RnSmallVeblenOrdinal.val (iterSvo d n) :=
      hn.le.trans (val_iterSvo_ge d n)
    exact ⟨x, (RnSmallVeblenOrdinal.Cov.le _ hCx).trans_lt hzb', hux,
      (opow_dvd_opow ω hle).trans hdiv⟩

/-- Source multiplicative lower bound for `(d + 3)`-point `<₂`-chains (`d ≥ 0`):
if `Chain rows (d + 1) c b`, then `svoStep (d + 1) * ω^ω ≤ c`. -/
theorem chain_sharp_source_le (hR : presents (· ≤ 2) false rows) {d : ℕ} {c b : Ord}
    (hCh : Chain rows (d + 1) c b) :
    svoStep (d + 1) * (ω : Ord) ^ ω ≤ c := by
  obtain ⟨m, hCh_cm, hmb, h2mb⟩ := hCh
  have hcm : c < m := Chain.lt hCh_cm
  have h2cm : rows 2 c m := Chain.rowTwo hR hCh_cm
  have h1mb : rows 1 m b := rowOne_of_rowTwo hR h2mb
  exact mul_opow_omega0_le_of_nat (isSuccLimit_svoStep (d + 1)).bot_lt fun n => by
    obtain ⟨bn, _, hfn⟩ := exists_forkPos_below hR hcm hmb h2cm h1mb n
    exact forkPos_mul_opow_le hR hfn
      (fun _ _ hyc h1yc => svoStep_dvd_rowOne_pred hR (d + 1) ⟨m, hCh_cm, hmb, h2mb⟩ hyc h1yc)

/-- **Uniform vertex-by-vertex sharp lower bound along any `(d + 3)`-point `<₂`-chain:**
for a chain `f : Fin (d + 3) → Ord` with `f 0 <₂ f 1 <₂ ... <₂ f (d + 2)`:
- `svoStep (d + 1) * ω^ω ≤ f 0`
- `svoStep (d + 1) * (ω^ω + ω * k) ≤ f k` for every `1 ≤ k ≤ d + 1`
- `svoStep (d + 1) * (ω^ω + ω * (d + 1)) + svoStep (d + 1) ≤ f (d + 2)`. -/
theorem chain_vertices_sharp_le (hR : presents (· ≤ 2) false rows) {d : ℕ}
    {f : Fin (d + 3) → Ord} (hf_mono : StrictMono f)
    (hf_rel : ∀ i : Fin (d + 2), rows 2 (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)) :
    (∀ k : ℕ, (hk : k ≤ d + 1) →
      svoStep (d + 1) * ((ω : Ord) ^ ω + ω * (k : Ord)) ≤ f ⟨k, by omega⟩) ∧
    svoStep (d + 1) * ((ω : Ord) ^ ω + ω * ((d + 1 : ℕ) : Ord)) + svoStep (d + 1) ≤
      f ⟨d + 2, by omega⟩ := by
  have h2_all : ∀ i j : Fin (d + 3), i < j → rows 2 (f i) (f j) := by
    intro i j hij
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hij
    induction k generalizing j with
    | zero =>
      have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by omega)
      rw [hj]
      exact hf_rel ⟨i.val, by omega⟩
    | succ k ih =>
      have hmid_lt : i.val + k + 1 < d + 3 := by omega
      have h1 : rows 2 (f i) (f ⟨i.val + k + 1, hmid_lt⟩) :=
        ih ⟨i.val + k + 1, hmid_lt⟩ (Fin.mk_lt_mk.2 (by omega)) rfl
      have h2 : rows 2 (f ⟨i.val + k + 1, hmid_lt⟩) (f j) := by
        have hj : j = ⟨i.val + k + 1 + 1, by omega⟩ := Fin.ext (by omega)
        rw [hj]
        exact hf_rel ⟨i.val + k + 1, by omega⟩
      exact rowTwo_trans hR h1 h2
  have hChain_prefix : ∀ k : ℕ, (hk : k ≤ d + 1) →
      Chain rows k (f ⟨0, by omega⟩) (f ⟨k + 1, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨hf_mono (show (⟨0, by omega⟩ : Fin (d + 3)) < ⟨1, by omega⟩ from
        Fin.mk_lt_mk.2 (by decide)), hf_rel ⟨0, by omega⟩⟩
    | succ k ih =>
      intro hk
      exact ⟨f ⟨k + 1, by omega⟩, ih (by omega),
        hf_mono (show (⟨k + 1, by omega⟩ : Fin (d + 3)) < ⟨k + 2, by omega⟩ from
          Fin.mk_lt_mk.2 (by omega)),
        hf_rel ⟨k + 1, by omega⟩⟩
  have hCh_full : Chain rows (d + 1) (f ⟨0, by omega⟩) (f ⟨d + 2, by omega⟩) :=
    hChain_prefix (d + 1) le_rfl
  have hgap : ∀ b', rows 2 (f ⟨0, by omega⟩) b' → ∀ y < b', y + svoStep (d + 1) ≤ b' :=
    fun b' h2 => svoStep_target_add_le hR (d + 1) hCh_full h2
  have hstep : ∀ k : ℕ, (hk : k ≤ d + 1) →
      svoStep (d + 1) * ((ω : Ord) ^ ω + ω * (k : Ord)) ≤ f ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using chain_sharp_source_le hR hCh_full
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hlt_prev : f ⟨k, by omega⟩ < f ⟨k + 1, by omega⟩ :=
        hf_mono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
      have hlt_next : f ⟨k + 1, by omega⟩ < f ⟨k + 2, by omega⟩ :=
        hf_mono (Fin.mk_lt_mk.2 (Nat.lt_succ_self (k + 1)))
      have h0_lt : f ⟨0, by omega⟩ < f ⟨k + 1, by omega⟩ :=
        hf_mono (Fin.mk_lt_mk.2 (Nat.succ_pos k))
      have h2_0 : rows 2 (f ⟨0, by omega⟩) (f ⟨k + 1, by omega⟩) :=
        h2_all ⟨0, by omega⟩ ⟨k + 1, by omega⟩ (Fin.mk_lt_mk.2 (Nat.succ_pos k))
      have h1_next : rows 1 (f ⟨k + 1, by omega⟩) (f ⟨k + 2, by omega⟩) :=
        rowOne_of_rowTwo hR (hf_rel ⟨k + 1, by omega⟩)
      have hmul_step : f ⟨k, by omega⟩ + svoStep (d + 1) * ω ≤ f ⟨k + 1, by omega⟩ :=
        add_mul_omega0_le_of_step (P := fun _ => True) hlt_prev trivial (fun y hy _ => by
          obtain ⟨b', hb', hyb', h2b'⟩ :=
            p3_reflect_rowTwo_below hR h0_lt hlt_next h2_0 h1_next hy
          exact ⟨b', hb', trivial, hgap b' h2b' y hyb'⟩)
      calc svoStep (d + 1) * ((ω : Ord) ^ ω + ω * ((k + 1 : ℕ) : Ord))
          = svoStep (d + 1) * ((ω : Ord) ^ ω + (ω * (k : Ord) + ω)) := by
            congr 2; rw [Nat.cast_succ, mul_add, mul_one]
        _ = svoStep (d + 1) * ((ω : Ord) ^ ω + ω * (k : Ord)) + svoStep (d + 1) * ω := by
            rw [← add_assoc, mul_add]
        _ ≤ f ⟨k, by omega⟩ + svoStep (d + 1) * ω := add_le_add ih' le_rfl
        _ ≤ f ⟨k + 1, by omega⟩ := hmul_step
  refine ⟨hstep, ?_⟩
  have hpen := hstep (d + 1) le_rfl
  have hlt_top : f ⟨d + 1, by omega⟩ < f ⟨d + 2, by omega⟩ :=
    hf_mono (Fin.mk_lt_mk.2 (Nat.lt_succ_self (d + 1)))
  have h2_top : rows 2 (f ⟨0, by omega⟩) (f ⟨d + 2, by omega⟩) :=
    h2_all ⟨0, by omega⟩ ⟨d + 2, by omega⟩ (Fin.mk_lt_mk.2 (by omega))
  exact (add_le_add hpen le_rfl).trans (hgap _ h2_top _ hlt_top)

/-- **Unconditional sharp multiplicative & multi-vertex lower bound on `chainValue (d + 3)`:**
for every `d : ℕ`,
`svoStep (d + 1) * (ω^ω + ω * (d + 1)) + svoStep (d + 1) ≤ chainValue (d + 3)`. -/
theorem chainValue_sharp_lower_bound (d : ℕ) :
    svoStep (d + 1) * ((ω : Ord) ^ ω + ω * ((d + 1 : ℕ) : Ord)) + svoStep (d + 1) ≤
      chainValue (d + 3) := by
  have hR := RnWilken313.presents_rows
  obtain ⟨⟨f, ⟨hf_mono, hf_rel⟩, _, hf_max⟩, -⟩ :=
    chainValue_spec hR (N := d + 3) (by omega)
  have hsz : size (chainCode (d + 3)) = d + 3 := chainCode_size (d + 3)
  let g : Fin (d + 3) → Ord := fun i => f ⟨i.val, by omega⟩
  have hg_mono : StrictMono g := fun i j hij => hf_mono (Fin.mk_lt_mk.2 hij)
  have hg_rel : ∀ i : Fin (d + 2),
      RnWilken313.rows 2 (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩) := by
    intro i
    exact hf_rel 2 (by decide) ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
      ((chainCode_second (by dsimp; omega) (by dsimp; omega)).2 (by dsimp; omega))
  have htop : g ⟨d + 2, by omega⟩ ≤ chainValue (d + 3) :=
    hf_max ⟨⟨d + 2, by omega⟩, rfl⟩
  exact (chain_vertices_sharp_le hR hg_mono hg_rel).2.trans htop

/-! ### 2. Sharp multiplicative & additive lower bound for `chain2Code` at `φ(ω, 0, 0)` -/

private theorem isSuccLimit_phiOmega00 : Order.IsSuccLimit phiOmega00 := by
  have hpos : 0 < phiOmega00 := by
    rw [phiOmega00_eq_iSup]
    exact lt_of_lt_of_le (sec_pos 0) (le_ciSup bddAbove_of_small 0)
  rw [← omega0_opow_phiOmega00]
  exact Ordinal.isSuccLimit_opow_left isSuccLimit_omega0 hpos.ne'

private theorem sec_le_sec_succ (j : ℕ) : sec j 0 ≤ sec (j + 1) 0 := by
  have hmem : sec (j + 1) 0 ∈ Set.range (FiniteArityVeblen.Sec 1 F ((j + 1 : ℕ) : Ord)) :=
    ⟨0, rfl⟩
  have hfix : tveb j (sec (j + 1) 0) 0 = sec (j + 1) 0 := by
    have h := (LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading 0 F_normal F_pos
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))).1 hmem (j : Ord)
      (by exact_mod_cast Nat.lt_succ_self j)
    simpa [tveb, sec, FiniteArityVeblen.Sec, LogicUnity.Lanes.AstraA6.leadingCoordinates,
      LogicUnity.Lanes.AstraA6.finiteVeblen] using h
  rw [← hfix]
  have h0 : sec j 0 = tveb j 0 0 := by rw [tveb, veblenWith_zero]
  rw [h0]
  exact (isNormal_veblenWith_zero (sec_normal j) (sec_pos j)).monotone zero_le

/-- **`<₁`-predecessor divisibility for `φ(ω, 0, 0)` on any 3-point `<₂`-chain `c <₂ b <₂ d`:**
for every `y ≤ c` with `rows 1 y c`, `phiOmega00 ∣ y`. -/
theorem phiOmega00_dvd_rowOne_pred (hR : presents (· ≤ 2) false rows) {c b d y : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h2bd : rows 2 b d)
    (hyc : y ≤ c) (h1yc : rows 1 y c) :
    phiOmega00 ∣ y := by
  rw [← omega0_opow_phiOmega00]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  rw [phiOmega00_eq_iSup] at hβ
  obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.1 hβ
  have hP : RnTernaryVeblen.PatBase rows (j + 1) .nil 0 c b := chain2_P hR hcb hbd h2cb h2bd (j + 1)
  have hβ_lt : β < sec (j + 1) 0 := hj.trans_le (sec_le_sec_succ j)
  have hβ_lvl : β < tveb (j + 1) (RnTernaryVeblen.lvlOrd (j + 1) .nil 0) 0 := by
    simpa [RnTernaryVeblen.lvlOrd, RnTernaryVeblen.val, tveb, veblenWith_zero] using hβ_lt
  obtain ⟨d', _, hcd', h2cd'⟩ := RnTernaryVeblen.PatBase.exists_rowTwo hP
  have h1cd' : rows 1 c d' := rowOne_of_rowTwo hR h2cd'
  have h1yd' : rows 1 y d' := presented_row_trans hR (by decide) h1yc h1cd'
  obtain ⟨s, hβs, hcof⟩ := RnTernaryVeblen.patBase_cofinal_c hR hP hβ_lvl
  obtain ⟨z, hzd', hCs⟩ := (RnTernaryVeblen.Cov.ex s).lift hR h2cd' hcof c hcd'
  have hcz1 : rows 1 c z := rowOne_between hR (by decide) hCs.le hzd'.le h1cd'
  obtain ⟨z', hz'y, x', hux', hCx', hx'1⟩ :=
    RnTernaryVeblen.wrap_reflect_at hR h1yd' hyc hzd' hCs hcz1 u hu
  exact ⟨x', hux', hCx'.le.trans_lt hz'y,
    (opow_dvd_opow ω hβs).trans (RnTernaryVeblen.rank hR _ s rfl x' z' hx'1 hCx')⟩

/-- **`Π₂`-lifted target gap for `φ(ω, 0, 0)` on any 3-point `<₂`-chain `c <₂ b <₂ d`:**
for every `b'` with `rows 2 c b'` and every `y < b'`, `y + phiOmega00 ≤ b'`. -/
theorem phiOmega00_target_add_le (hR : presents (· ≤ 2) false rows) {c b d b' : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h2bd : rows 2 b d)
    (h2cb' : rows 2 c b') :
    ∀ y < b', y + phiOmega00 ≤ b' := by
  rw [← omega0_opow_phiOmega00]
  refine add_opow_le_of_cofinal isSuccLimit_phiOmega00 fun β hβ => ?_
  rw [phiOmega00_eq_iSup] at hβ
  obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.1 hβ
  have hP : RnTernaryVeblen.PatBase rows (j + 1) .nil 0 c b := chain2_P hR hcb hbd h2cb h2bd (j + 1)
  have hβ_lt : β < sec (j + 1) 0 := hj.trans_le (sec_le_sec_succ j)
  have hβ_lvl : β < tveb (j + 1) (RnTernaryVeblen.lvlOrd (j + 1) .nil 0) 0 := by
    simpa [RnTernaryVeblen.lvlOrd, RnTernaryVeblen.val, tveb, veblenWith_zero] using hβ_lt
  obtain ⟨d', _, hcd', h2cd'⟩ := RnTernaryVeblen.PatBase.exists_rowTwo hP
  have h1cd' : rows 1 c d' := rowOne_of_rowTwo hR h2cd'
  obtain ⟨s, hβs, hcof⟩ := RnTernaryVeblen.patBase_cofinal_c hR hP hβ_lvl
  obtain ⟨z₀, hz₀d', hCs₀⟩ := (RnTernaryVeblen.Cov.ex s).lift hR h2cd' hcof c hcd'
  have hcz₀1 : rows 1 c z₀ := rowOne_between hR (by decide) hCs₀.le hz₀d'.le h1cd'
  have hΦ : Ex rows (fun w z =>
      ∃ x, w < x ∧ (RnTernaryVeblen.Cov rows s x z ∧ rows 1 x z)) :=
    Ex.lt.comp ((RnTernaryVeblen.Cov.ex s).guard (by decide)) (fun _ _ h => h.1.le)
  have hc_cof : ∀ u < c, ∃ z < c, ∃ x, u < x ∧
      (RnTernaryVeblen.Cov rows s x z ∧ rows 1 x z) := fun u hu =>
    hΦ.reflect hR h1cd' hu ⟨z₀, hz₀d', c, hu, hCs₀, hcz₀1⟩
  have hb'_cof := hΦ.lift hR h2cb' hc_cof
  intro u hu
  obtain ⟨z, hzb', x, hux, hCx, h1x⟩ := hb'_cof u hu
  exact ⟨x, hCx.le.trans_lt hzb', hux,
    (opow_dvd_opow ω hβs).trans (RnTernaryVeblen.rank hR _ s rfl x z h1x hCx)⟩

/-- **Unconditional sharp multiplicative & additive lower bound on `chainValue 3` at `φ(ω, 0, 0)`:**
`phiOmega00 * (ω^ω + ω) + phiOmega00 ≤ chainValue 3`. -/
theorem chain2Value_sharp_lower_bound :
    phiOmega00 * ((ω : Ord) ^ ω + ω) + phiOmega00 ≤ chainValue 3 := by
  have hR := RnWilken313.presents_rows
  obtain ⟨⟨f, ⟨hf_mono, hf_rel⟩, _, hf_max⟩, -⟩ :=
    chainValue_spec hR (N := 3) (by decide)
  have hsz : size (chainCode 3) = 3 := chainCode_size 3
  let c : Ord := f ⟨0, by omega⟩
  let b : Ord := f ⟨1, by omega⟩
  let d : Ord := f ⟨2, by omega⟩
  have hcb : c < b := hf_mono (Fin.mk_lt_mk.2 (by decide))
  have hbd : b < d := hf_mono (Fin.mk_lt_mk.2 (by decide))
  have h2cb : RnWilken313.rows 2 c b := hf_rel 2 (by decide) ⟨0, by omega⟩ ⟨1, by omega⟩
    ((chainCode_second (show 0 < 3 by decide) (show 1 < 3 by decide)).2 (by decide))
  have h2bd : RnWilken313.rows 2 b d := hf_rel 2 (by decide) ⟨1, by omega⟩ ⟨2, by omega⟩
    ((chainCode_second (show 1 < 3 by decide) (show 2 < 3 by decide)).2 (by decide))
  have h2cd : RnWilken313.rows 2 c d := rowTwo_trans hR h2cb h2bd
  have h1bd : RnWilken313.rows 1 b d := rowOne_of_rowTwo hR h2bd
  have hc_le : phiOmega00 * (ω : Ord) ^ ω ≤ c :=
    mul_opow_omega0_le_of_nat isSuccLimit_phiOmega00.bot_lt fun n => by
      obtain ⟨bn, _, hfn⟩ := exists_forkPos_below hR hcb hbd h2cb h1bd n
      exact forkPos_mul_opow_le hR hfn
        (fun _ _ hyc h1yc => phiOmega00_dvd_rowOne_pred hR hcb hbd h2cb h2bd hyc h1yc)
  have hcb_gap : c + phiOmega00 * ω ≤ b :=
    add_mul_omega0_le_of_step (P := fun _ => True) hcb trivial (fun y hyb _ => by
      obtain ⟨b', hb'b, hyb', h2cb'⟩ := p3_reflect_rowTwo_below hR hcb hbd h2cb h1bd hyb
      exact ⟨b', hb'b, trivial, phiOmega00_target_add_le hR hcb hbd h2cb h2bd h2cb' y hyb'⟩)
  have hb_le : phiOmega00 * ((ω : Ord) ^ ω + ω) ≤ b := by
    calc phiOmega00 * ((ω : Ord) ^ ω + ω)
        = phiOmega00 * (ω : Ord) ^ ω + phiOmega00 * ω := mul_add _ _ _
      _ ≤ c + phiOmega00 * ω := add_le_add hc_le le_rfl
      _ ≤ b := hcb_gap
  have hd_le : phiOmega00 * ((ω : Ord) ^ ω + ω) + phiOmega00 ≤ d :=
    (add_le_add hb_le le_rfl).trans (phiOmega00_target_add_le hR hcb hbd h2cb h2bd h2cd b hbd)
  exact hd_le.trans (hf_max ⟨⟨2, by omega⟩, rfl⟩)

/-! ### 3. Unconditional higher-order `R_n` (`n ≥ 2`) initial-segment transfer and strict separation (`n ≥ 3`) -/

/-- Lift an order-2 pattern code `c` to an order-`n` code by setting all higher relations `k ≥ 3`
to equality `i = j`. -/
@[irreducible] noncomputable def liftCode (n c : ℕ) : ℕ :=
  encodeMatrix n (size c) (fun k i j => if k ≤ 2 then decide (rel c k i j) else decide (i = j))

theorem liftCode_size (n c : ℕ) : size (liftCode n c) = size c := by
  unfold liftCode; exact size_encodeMatrix _ _ _

theorem liftCode_rel_le2 {n c k i j : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hkn : k ≤ n)
    (hi : i < size c) (hj : j < size c) :
    rel (liftCode n c) k i j ↔ rel c k i j := by
  unfold liftCode
  rw [rel_encodeMatrix _ _ _ hk1 hkn hi hj]
  simp [hk2]

theorem liftCode_rel_gt2 {n c k i j : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (hi : i < size c) (hj : j < size c) :
    rel (liftCode n c) k i j ↔ i = j := by
  unfold liftCode
  rw [rel_encodeMatrix _ _ _ (by omega) hkn hi hj]
  have hnot : ¬ k ≤ 2 := by omega
  simp [hnot]

theorem liftCode_pattern {n c : ℕ} (hn : 2 ≤ n) (hc : pattern 2 c) :
    pattern n (liftCode n c) := by
  refine ⟨by rw [liftCode_size]; exact hc.1, ?_⟩
  intro r hr x hx y hy z hz
  rw [liftCode_size] at hx hy hz
  have h0 (a b : ℕ) : rel (liftCode n c) 0 a b ↔ a ≤ b := by simp [rel]
  have h0c (a b : ℕ) : rel c 0 a b ↔ a ≤ b := by simp [rel]
  have h1le : 1 ≤ n := by omega
  by_cases hr0 : r = 0
  · subst hr0
    obtain ⟨hrefl, hsub, htrans, hbet⟩ := hc.2 0 (by decide) x hx y hy z hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (liftCode_rel_le2 (by decide) (by decide) h1le hx hx).2 hrefl
    · intro hxy
      exact (h0 x y).2 ((h0c x y).1 (hsub ((liftCode_rel_le2 (by decide) (by decide) h1le hx hy).1 hxy)))
    · intro hxy hyz
      exact (liftCode_rel_le2 (by decide) (by decide) h1le hx hz).2
        (htrans ((liftCode_rel_le2 (by decide) (by decide) h1le hx hy).1 hxy)
          ((liftCode_rel_le2 (by decide) (by decide) h1le hy hz).1 hyz))
    · intro hxy hyz hxz
      exact (liftCode_rel_le2 (by decide) (by decide) h1le hx hy).2
        (hbet ((h0c x y).2 ((h0 x y).1 hxy)) ((h0c y z).2 ((h0 y z).1 hyz))
          ((liftCode_rel_le2 (by decide) (by decide) h1le hx hz).1 hxz))
  · by_cases hr1 : r = 1
    · subst hr1
      obtain ⟨hrefl, hsub, htrans, hbet⟩ := hc.2 1 (by decide) x hx y hy z hz
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (liftCode_rel_le2 (by decide) (by decide) hn hx hx).2 hrefl
      · intro hxy
        exact (liftCode_rel_le2 (by decide) (by decide) h1le hx hy).2
          (hsub ((liftCode_rel_le2 (by decide) (by decide) hn hx hy).1 hxy))
      · intro hxy hyz
        exact (liftCode_rel_le2 (by decide) (by decide) hn hx hz).2
          (htrans ((liftCode_rel_le2 (by decide) (by decide) hn hx hy).1 hxy)
            ((liftCode_rel_le2 (by decide) (by decide) hn hy hz).1 hyz))
      · intro hxy hyz hxz
        exact (liftCode_rel_le2 (by decide) (by decide) hn hx hy).2
          (hbet ((liftCode_rel_le2 (by decide) (by decide) h1le hx hy).1 hxy)
            ((liftCode_rel_le2 (by decide) (by decide) h1le hy hz).1 hyz)
            ((liftCode_rel_le2 (by decide) (by decide) hn hx hz).1 hxz))
    · have hr2 : 2 ≤ r := by omega
      have hrr1 : 3 ≤ r + 1 := by omega
      have hle : r + 1 ≤ n := by omega
      have hrefl : rel (liftCode n c) (r + 1) x x :=
        (liftCode_rel_gt2 hrr1 hle hx hx).2 rfl
      have hsub : rel (liftCode n c) (r + 1) x y → rel (liftCode n c) r x y := by
        rw [liftCode_rel_gt2 hrr1 hle hx hy]
        rintro rfl
        by_cases hr2eq : r = 2
        · subst hr2eq
          rw [liftCode_rel_le2 (by decide) (by decide) hn hx hx]
          exact (hc.2 1 (by decide) x hx x hx x hx).1
        · exact (liftCode_rel_gt2 (by omega) (by omega) hx hx).2 rfl
      have htrans : rel (liftCode n c) (r + 1) x y → rel (liftCode n c) (r + 1) y z →
          rel (liftCode n c) (r + 1) x z := by
        rw [liftCode_rel_gt2 hrr1 hle hx hy, liftCode_rel_gt2 hrr1 hle hy hz,
          liftCode_rel_gt2 hrr1 hle hx hz]
        rintro rfl rfl; rfl
      have hbetween : rel (liftCode n c) r x y → rel (liftCode n c) r y z →
          rel (liftCode n c) (r + 1) x z → rel (liftCode n c) (r + 1) x y := by
        rw [liftCode_rel_gt2 hrr1 hle hx hz, liftCode_rel_gt2 hrr1 hle hx hy]
        rintro hxy hyz rfl
        have hle_xy : x ≤ y := by
          by_cases hr2eq : r = 2
          · subst hr2eq
            have h2xy := (liftCode_rel_le2 (by decide) (by decide) hn hx hy).1 hxy
            have h1xy := (hc.2 1 (by decide) x hx y hy y hy).2.1 h2xy
            have h0xy := (hc.2 0 (by decide) x hx y hy y hy).2.1 h1xy
            exact (h0c x y).1 h0xy
          · exact ((liftCode_rel_gt2 (by omega) (by omega) hx hy).1 hxy).le
        have hle_yx : y ≤ x := by
          by_cases hr2eq : r = 2
          · subst hr2eq
            have h2yx := (liftCode_rel_le2 (by decide) (by decide) hn hy hx).1 hyz
            have h1yx := (hc.2 1 (by decide) y hy x hx x hx).2.1 h2yx
            have h0yx := (hc.2 0 (by decide) y hy x hx x hx).2.1 h1yx
            exact (h0c y x).1 h0yx
          · exact ((liftCode_rel_gt2 (by omega) (by omega) hy hx).1 hyz).le
        exact le_antisymm hle_xy hle_yx
      exact ⟨hrefl, hsub, htrans, hbetween⟩

/-- Truncate any order-`n` pattern code `d` (`n ≥ 2`) to its order-2 shadow. -/
@[irreducible] noncomputable def truncCode2 (d : ℕ) : ℕ :=
  encodeMatrix 2 (size d) (fun k i j => decide (rel d k i j))

theorem truncCode2_size (d : ℕ) : size (truncCode2 d) = size d := by
  unfold truncCode2; exact size_encodeMatrix _ _ _

theorem truncCode2_rel {d k i j : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hi : i < size d) (hj : j < size d) :
    rel (truncCode2 d) k i j ↔ rel d k i j := by
  unfold truncCode2
  rw [rel_encodeMatrix _ _ _ hk1 hk2 hi hj]
  simp

theorem truncCode2_pattern {n d : ℕ} (hn : 2 ≤ n) (hd : pattern n d) :
    pattern 2 (truncCode2 d) := by
  refine ⟨by rw [truncCode2_size]; exact hd.1, ?_⟩
  intro r hr x hx y hy z hz
  rw [truncCode2_size] at hx hy hz
  have h0 (a b : ℕ) : rel (truncCode2 d) 0 a b ↔ a ≤ b := by simp [rel]
  have h0d (a b : ℕ) : rel d 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · have hspec := hd.2 0 (by omega) x hx y hy z hz
    simpa [truncCode2_rel (show 1 ≤ 1 by decide) (show 1 ≤ 2 by decide), h0, h0d,
      hx, hy, hz] using hspec
  · have hspec := hd.2 1 (by omega) x hx y hy z hz
    simpa [truncCode2_rel (show 1 ≤ 1 by decide) (show 1 ≤ 2 by decide),
      truncCode2_rel (show 1 ≤ 2 by decide) (show 2 ≤ 2 by decide),
      hx, hy, hz] using hspec

private theorem covers_liftCode_iff {R : Rows} (hR : presents (fun _ => True) false R)
    {n c : ℕ} (hn : 2 ≤ n) (f : Fin (size c) → Ord) :
    covers R n (liftCode n c) (fun i => f ⟨i.val, by rw [← liftCode_size n c]; exact i.isLt⟩) ↔
      covers R 2 c f := by
  have hsz : size (liftCode n c) = size c := liftCode_size n c
  constructor
  · rintro ⟨hmono, hrel⟩
    refine ⟨fun i j hij => hmono (a := ⟨i.val, by omega⟩) (b := ⟨j.val, by omega⟩)
      (Fin.mk_lt_mk.2 hij), ?_⟩
    intro k hk i j hij
    by_cases hk0 : k = 0
    · subst hk0
      have h := hrel 0 (by omega) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        (by simpa [rel] using hij)
      exact h
    · have hk1 : 1 ≤ k := by omega
      have h := hrel k (by omega) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        ((liftCode_rel_le2 hk1 hk (by omega) i.isLt j.isLt).2 hij)
      exact h
  · rintro ⟨hmono, hrel⟩
    refine ⟨fun i j hij => hmono (Fin.mk_lt_mk.2 hij), ?_⟩
    intro k hk i j hij
    have hi : i.val < size c := by omega
    have hj : j.val < size c := by omega
    by_cases hk0 : k = 0
    · subst hk0
      exact hrel 0 (by decide) ⟨i.val, hi⟩ ⟨j.val, hj⟩ (by simpa [rel] using hij)
    · by_cases hk2 : k ≤ 2
      · exact hrel k hk2 ⟨i.val, hi⟩ ⟨j.val, hj⟩
          ((liftCode_rel_le2 (by omega) hk2 hk hi hj).1 hij)
      · have heq : i.val = j.val := (liftCode_rel_gt2 (by omega) hk hi hj).1 hij
        have hfin : (⟨i.val, hi⟩ : Fin (size c)) = ⟨j.val, hj⟩ := Fin.ext heq
        dsimp only
        rw [hfin]
        exact Proofs.N61.row_reflexive hR (by omega) trivial (f ⟨j.val, hj⟩)

/-- For every `n ≥ 2` and every valid order-2 code `c`, lifting `c` to order `n` preserves its
canonical unmarked value exactly: `canonicalValue n (liftCode n c) = canonicalValue 2 c`. -/
theorem canonicalValue_liftCode {n c : ℕ} (hn : 2 ≤ n) (hc : pattern 2 c) :
    canonicalValue n (liftCode n c) = canonicalValue 2 c := by
  have hR := Proofs.N27.presents_canon (fun _ => True) false
  have hval2 := canonicalValue_spec hc
  have hvaln := canonicalValue_spec (liftCode_pattern hn hc)
  have hsz : size (liftCode n c) = size c := liftCode_size n c
  have hle1 : canonicalValue n (liftCode n c) ≤ canonicalValue 2 c := by
    obtain ⟨f, hcov2, hgr⟩ := hval2.1
    refine hvaln.2 ⟨fun i => f ⟨i.val, by omega⟩,
      (covers_liftCode_iff hR hn f).2 hcov2, ?_⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := hgr.1
      exact ⟨⟨i.val, by omega⟩, hi⟩
    · rintro _ ⟨i, rfl⟩
      exact hgr.2 ⟨⟨i.val, by omega⟩, rfl⟩
  have hle2 : canonicalValue 2 c ≤ canonicalValue n (liftCode n c) := by
    obtain ⟨g, hcovn, hgr⟩ := hvaln.1
    let f : Fin (size c) → Ord := fun i => g ⟨i.val, by omega⟩
    have hcovn' : covers (canon (fun _ => True) false) n (liftCode n c)
        (fun i => f ⟨i.val, by omega⟩) := by
      convert hcovn using 1
    refine hval2.2 ⟨f, (covers_liftCode_iff hR hn f).1 hcovn', ?_⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := hgr.1
      exact ⟨⟨i.val, by omega⟩, hi⟩
    · rintro _ ⟨i, rfl⟩
      exact hgr.2 ⟨⟨i.val, by omega⟩, rfl⟩
  exact le_antisymm hle1 hle2

/-- **`canonicalRange 2 ⊆ canonicalRange n`** for every `n ≥ 2`. -/
theorem canonicalRange_two_subset {n : ℕ} (hn : 2 ≤ n) :
    canonicalRange 2 ⊆ canonicalRange n := by
  rintro x ⟨c, hc, rfl⟩
  exact ⟨liftCode n c, liftCode_pattern hn hc, canonicalValue_liftCode hn hc⟩

/-- **Exact initial-segment characterization:** for every `n ≥ 2`,
`canonicalRange 2 = {v ∈ canonicalRange n | v < coreBound}`. -/
theorem canonicalRange_two_eq_lt_coreBound {n : ℕ} (hn : 2 ≤ n) :
    canonicalRange 2 = {v : Ord | v ∈ canonicalRange n ∧ v < coreBound} := by
  ext v
  constructor
  · intro hv
    exact ⟨canonicalRange_two_subset hn hv,
      RnKappaIndex.canonical_lt_coreBound ⟨v, hv⟩⟩
  · rintro ⟨⟨d, hd, rfl⟩, hv_lt⟩
    have hR := Proofs.N27.presents_canon (fun _ => True) false
    have hvaln := canonicalValue_spec hd
    obtain ⟨f, hcovn, hf_le⟩ := hvaln.1
    have hno_high : ∀ k, 3 ≤ k → k ≤ n → ∀ i j : Fin (size d),
        rel d k i.val j.val → i = j := by
      intro k hk3 hkn i j hrel
      have hRk := hcovn.2 k hkn i j hrel
      have hle_ord : f i ≤ f j := ((hR.2 k (by omega) trivial (f i) (f j)).1 hRk).1
      rcases hle_ord.lt_or_eq with hlt | heq
      · have hcb : coreBound < f j :=
          RnAllRowCore313.no_proper_higher_row_le_coreBound hR trivial trivial k hk3 trivial
            (f i) (f j) hlt hRk
        have hfj : f j < coreBound := (hf_le.2 ⟨j, rfl⟩).trans_lt hv_lt
        exact absurd (hcb.trans hfj) (lt_irrefl _)
      · exact hcovn.1.injective heq
    have hsz : size (truncCode2 d) = size d := truncCode2_size d
    have hcov_iff : ∀ g : Fin (size d) → Ord,
        covers (canon (fun _ => True) false) 2 (truncCode2 d)
          (fun i => g ⟨i.val, by omega⟩) ↔
        covers (canon (fun _ => True) false) n d g := by
      intro g
      constructor
      · rintro ⟨hmono, hrel⟩
        refine ⟨fun i j hij => hmono (a := ⟨i.val, by omega⟩) (b := ⟨j.val, by omega⟩)
          (Fin.mk_lt_mk.2 hij), ?_⟩
        intro k hkn i j hij
        by_cases hk0 : k = 0
        · subst hk0
          exact hrel 0 (by decide) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by simpa [rel] using hij)
        · by_cases hk2 : k ≤ 2
          · exact hrel k hk2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
              ((truncCode2_rel (by omega) hk2 i.isLt j.isLt).2 hij)
          · have heq := hno_high k (by omega) hkn i j hij
            rw [heq]
            exact Proofs.N61.row_reflexive hR (by omega) trivial (g j)
      · rintro ⟨hmono, hrel⟩
        refine ⟨fun i j hij => hmono (Fin.mk_lt_mk.2 hij), ?_⟩
        intro k hk2 i j hij
        have hi : i.val < size d := by omega
        have hj : j.val < size d := by omega
        by_cases hk0 : k = 0
        · subst hk0
          exact hrel 0 (by omega) ⟨i.val, hi⟩ ⟨j.val, hj⟩ (by simpa [rel] using hij)
        · exact hrel k (by omega) ⟨i.val, hi⟩ ⟨j.val, hj⟩
            ((truncCode2_rel (by omega) hk2 hi hj).1 hij)
    have htd : pattern 2 (truncCode2 d) := truncCode2_pattern hn hd
    have hval2 := canonicalValue_spec htd
    have heq_val : canonicalValue 2 (truncCode2 d) = canonicalValue n d := by
      refine le_antisymm ?_ ?_
      · refine hval2.2 ⟨fun i => f ⟨i.val, by omega⟩, (hcov_iff f).2 hcovn, ?_⟩
        refine ⟨?_, ?_⟩
        · obtain ⟨i, hi⟩ := hf_le.1
          exact ⟨⟨i.val, by omega⟩, hi⟩
        · rintro _ ⟨i, rfl⟩
          exact hf_le.2 ⟨⟨i.val, by omega⟩, rfl⟩
      · obtain ⟨g, hcov2, hg_le⟩ := hval2.1
        let g' : Fin (size d) → Ord := fun i => g ⟨i.val, by omega⟩
        have hcov2' : covers (canon (fun _ => True) false) 2 (truncCode2 d)
            (fun i => g' ⟨i.val, by omega⟩) := by
          convert hcov2 using 1
        refine hvaln.2 ⟨g', (hcov_iff g').1 hcov2', ?_⟩
        refine ⟨?_, ?_⟩
        · obtain ⟨i, hi⟩ := hg_le.1
          exact ⟨⟨i.val, by omega⟩, hi⟩
        · rintro _ ⟨i, rfl⟩
          exact hg_le.2 ⟨⟨i.val, by omega⟩, rfl⟩
    exact ⟨truncCode2 d, htd, heq_val⟩

/-- Lift a canonical order-2 element into `canonicalRange n` (`n ≥ 2`). -/
noncomputable def liftCanon (n : ℕ) (hn : 2 ≤ n) (v : canonicalRange 2) : canonicalRange n :=
  ⟨v.1, canonicalRange_two_subset hn v.2⟩

/-- **Exact `valueIndex` preservation:** lifting `canonicalRange 2` into `canonicalRange n`
(`n ≥ 2`) preserves Carlson's κ-index verbatim. -/
theorem valueIndex_lift_eq {n : ℕ} (hn : 2 ≤ n) (v : canonicalRange 2) :
    valueIndex (liftCanon n hn v) = valueIndex v := by
  have hwf : WellFounded ((· < ·) : canonicalRange 2 → canonicalRange 2 → Prop) :=
    InvImage.wf Subtype.val Ordinal.lt_wf
  induction v using hwf.induction with
  | h v ih =>
    apply le_antisymm
    · refine le_of_forall_lt fun α hα => ?_
      obtain ⟨w, hw⟩ := valueIndex_surjective_below (hα.trans (valueIndex_lt_answer (liftCanon n hn v)))
      have hw_lt : w.1 < v.1 := by
        have : valueIndex w < valueIndex (liftCanon n hn v) := hw ▸ hα
        exact (valueIndex_lt_iff w (liftCanon n hn v)).1 this
      have hw_cb : w.1 < coreBound := hw_lt.trans (RnKappaIndex.canonical_lt_coreBound v)
      have hw2 : w.1 ∈ canonicalRange 2 := by
        rw [canonicalRange_two_eq_lt_coreBound hn]; exact ⟨w.2, hw_cb⟩
      let w2 : canonicalRange 2 := ⟨w.1, hw2⟩
      have hw_eq : liftCanon n hn w2 = w := Subtype.ext rfl
      have hidx : valueIndex w = valueIndex w2 := by rw [← hw_eq]; exact ih w2 hw_lt
      rw [← hw, hidx]
      exact (valueIndex_lt_iff w2 v).2 hw_lt
    · refine le_of_forall_lt fun α hα => ?_
      obtain ⟨w2, hw2⟩ := valueIndex_surjective_below (hα.trans (valueIndex_lt_answer v))
      have hw_lt : w2.1 < v.1 := (valueIndex_lt_iff w2 v).1 (hw2 ▸ hα)
      have hidx : valueIndex (liftCanon n hn w2) = valueIndex w2 := ih w2 hw_lt
      rw [← hw2, ← hidx]
      exact (valueIndex_lt_iff (liftCanon n hn w2) (liftCanon n hn v)).2 hw_lt

/-- **Unconditional monotonicity of `canonicalAnswer`:** `canonicalAnswer 2 ≤ canonicalAnswer n`
for every `n ≥ 2`. -/
theorem canonicalAnswer_two_le {n : ℕ} (hn : 2 ≤ n) :
    canonicalAnswer 2 ≤ canonicalAnswer n := by
  refine le_of_forall_lt fun α hα => ?_
  obtain ⟨v, rfl⟩ := valueIndex_surjective_below hα
  rw [← valueIndex_lift_eq hn v]
  exact valueIndex_lt_answer (liftCanon n hn v)

/-- **Unconditional Small Veblen Ordinal lower bound at every order `n ≥ 2`:**
`smallVeblenOrdinal ≤ canonicalAnswer n`. -/
theorem smallVeblenOrdinal_le_canonicalAnswer_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    smallVeblenOrdinal ≤ canonicalAnswer n :=
  smallVeblenOrdinal_le_canonicalAnswer.trans (canonicalAnswer_two_le hn)

/-- The 2-point order-`n` pattern `0 <₃ 1` (`n ≥ 3`): `i ≤ j` for `k ≤ 3`, `i = j` for `k ≥ 4`. -/
@[irreducible] def row3PairCode (n : ℕ) : ℕ :=
  encodeMatrix n 2 (fun k i j => if k ≤ 3 then decide (i ≤ j) else decide (i = j))

theorem row3PairCode_size (n : ℕ) : size (row3PairCode n) = 2 := by
  unfold row3PairCode; exact size_encodeMatrix _ _ _

theorem row3PairCode_rel_le3 {n k i j : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hkn : k ≤ n)
    (hi : i < 2) (hj : j < 2) :
    rel (row3PairCode n) k i j ↔ i ≤ j := by
  unfold row3PairCode
  rw [rel_encodeMatrix _ _ _ hk1 hkn hi hj]
  simp [hk3]

theorem row3PairCode_rel_gt3 {n k i j : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n)
    (hi : i < 2) (hj : j < 2) :
    rel (row3PairCode n) k i j ↔ i = j := by
  unfold row3PairCode
  rw [rel_encodeMatrix _ _ _ (by omega) hkn hi hj]
  have hnot : ¬ k ≤ 3 := by omega
  simp [hnot]

theorem row3PairCode_pattern {n : ℕ} (hn : 3 ≤ n) : pattern n (row3PairCode n) := by
  refine ⟨by rw [row3PairCode_size]; decide, ?_⟩
  intro r hr x hx y hy z hz
  rw [row3PairCode_size] at hx hy hz
  have h0 (a b : ℕ) : rel (row3PairCode n) 0 a b ↔ a ≤ b := by simp [rel]
  have h1le : 1 ≤ n := by omega
  have h2le : 2 ≤ n := by omega
  by_cases hr2 : r ≤ 2
  · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · refine ⟨(row3PairCode_rel_le3 (by decide) (by decide) h1le hx hx).2 le_rfl, ?_, ?_, ?_⟩
      · intro h; exact (h0 x y).2 ((row3PairCode_rel_le3 (by decide) (by decide) h1le hx hy).1 h)
      · intro h1 h2
        exact (row3PairCode_rel_le3 (by decide) (by decide) h1le hx hz).2
          (le_trans ((row3PairCode_rel_le3 (by decide) (by decide) h1le hx hy).1 h1)
            ((row3PairCode_rel_le3 (by decide) (by decide) h1le hy hz).1 h2))
      · intro h1 _ _
        exact (row3PairCode_rel_le3 (by decide) (by decide) h1le hx hy).2 ((h0 x y).1 h1)
    · refine ⟨(row3PairCode_rel_le3 (by decide) (by decide) h2le hx hx).2 le_rfl, ?_, ?_, ?_⟩
      · intro h
        exact (row3PairCode_rel_le3 (by decide) (by decide) h1le hx hy).2
          ((row3PairCode_rel_le3 (by decide) (by decide) h2le hx hy).1 h)
      · intro h1 h2
        exact (row3PairCode_rel_le3 (by decide) (by decide) h2le hx hz).2
          (le_trans ((row3PairCode_rel_le3 (by decide) (by decide) h2le hx hy).1 h1)
            ((row3PairCode_rel_le3 (by decide) (by decide) h2le hy hz).1 h2))
      · intro h1 _ _
        exact (row3PairCode_rel_le3 (by decide) (by decide) h2le hx hy).2
          ((row3PairCode_rel_le3 (by decide) (by decide) h1le hx hy).1 h1)
    · refine ⟨(row3PairCode_rel_le3 (by decide) (by decide) hn hx hx).2 le_rfl, ?_, ?_, ?_⟩
      · intro h
        exact (row3PairCode_rel_le3 (by decide) (by decide) h2le hx hy).2
          ((row3PairCode_rel_le3 (by decide) (by decide) hn hx hy).1 h)
      · intro h1 h2
        exact (row3PairCode_rel_le3 (by decide) (by decide) hn hx hz).2
          (le_trans ((row3PairCode_rel_le3 (by decide) (by decide) hn hx hy).1 h1)
            ((row3PairCode_rel_le3 (by decide) (by decide) hn hy hz).1 h2))
      · intro h1 _ _
        exact (row3PairCode_rel_le3 (by decide) (by decide) hn hx hy).2
          ((row3PairCode_rel_le3 (by decide) (by decide) h2le hx hy).1 h1)
  · have hrr1 : 4 ≤ r + 1 := by omega
    have hle : r + 1 ≤ n := by omega
    refine ⟨(row3PairCode_rel_gt3 hrr1 hle hx hx).2 rfl, ?_, ?_, ?_⟩
    · rw [row3PairCode_rel_gt3 hrr1 hle hx hy]
      rintro rfl
      by_cases hr3 : r = 3
      · subst hr3
        exact (row3PairCode_rel_le3 (by decide) (by decide) hn hx hx).2 le_rfl
      · exact (row3PairCode_rel_gt3 (by omega) (by omega) hx hx).2 rfl
    · rw [row3PairCode_rel_gt3 hrr1 hle hx hy, row3PairCode_rel_gt3 hrr1 hle hy hz,
        row3PairCode_rel_gt3 hrr1 hle hx hz]
      rintro rfl rfl; rfl
    · rw [row3PairCode_rel_gt3 hrr1 hle hx hz, row3PairCode_rel_gt3 hrr1 hle hx hy]
      rintro hxy hyz rfl
      by_cases hr3 : r = 3
      · subst hr3
        have h1 := (row3PairCode_rel_le3 (by decide) (by decide) hn hx hy).1 hxy
        have h2 := (row3PairCode_rel_le3 (by decide) (by decide) hn hy hx).1 hyz
        omega
      · exact (row3PairCode_rel_gt3 (by omega) (by omega) hx hy).1 hxy

/-- For every `n ≥ 3`, `canonicalValue n (row3PairCode n) > coreBound`. -/
theorem coreBound_lt_row3PairValue {n : ℕ} (hn : 3 ≤ n) :
    coreBound < canonicalValue n (row3PairCode n) := by
  have hR := Proofs.N27.presents_canon (fun _ => True) false
  have hval := canonicalValue_spec (row3PairCode_pattern hn)
  obtain ⟨f, hcov, hf_le⟩ := hval.1
  have hsz : size (row3PairCode n) = 2 := row3PairCode_size n
  let i0 : Fin (size (row3PairCode n)) := ⟨0, by omega⟩
  let i1 : Fin (size (row3PairCode n)) := ⟨1, by omega⟩
  have hlt : f i0 < f i1 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
  have h3 : canon (fun _ => True) false 3 (f i0) (f i1) :=
    hcov.2 3 hn i0 i1
      ((row3PairCode_rel_le3 (by decide) (by decide) hn (by omega) (by omega)).2 (Nat.zero_le 1))
  have hcb := RnAllRowCore313.no_proper_higher_row_le_coreBound hR trivial trivial 3 le_rfl trivial
    (f i0) (f i1) hlt h3
  exact hcb.trans_le (hf_le.2 ⟨i1, rfl⟩)

/-- **Unconditional strict order-type separation for all `n ≥ 3`:**
`canonicalAnswer 2 < canonicalAnswer n`. -/
theorem canonicalAnswer_two_lt_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    canonicalAnswer 2 < canonicalAnswer n := by
  let w : canonicalRange n :=
    ⟨canonicalValue n (row3PairCode n), row3PairCode n, row3PairCode_pattern hn, rfl⟩
  have hle : canonicalAnswer 2 ≤ valueIndex w := by
    refine le_of_forall_lt fun α hα => ?_
    obtain ⟨v, rfl⟩ := valueIndex_surjective_below hα
    have hn2 : 2 ≤ n := by omega
    rw [← valueIndex_lift_eq hn2 v]
    refine (valueIndex_lt_iff (liftCanon n hn2 v) w).2 ?_
    exact (RnKappaIndex.canonical_lt_coreBound v).trans (coreBound_lt_row3PairValue hn)
  exact hle.trans_lt (valueIndex_lt_answer w)

/-- **Unconditional strict Small Veblen Ordinal separation for all `n ≥ 3`:**
`smallVeblenOrdinal < canonicalAnswer n`. -/
theorem smallVeblenOrdinal_lt_canonicalAnswer_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    smallVeblenOrdinal < canonicalAnswer n :=
  smallVeblenOrdinal_le_canonicalAnswer.trans_lt (canonicalAnswer_two_lt_of_three_le hn)

/-! ### 4. Unconditional `Roots` → `R_n` raw-BLP bridge (`n ≥ 2`) and `copyWithChild` encoding (`n ≥ 3`) -/

/-- Unconditional order-type-continuous encoder of all `AstraA3.Roots` into `canonicalRange n`
for every `n ≥ 2`. -/
noncomputable def rootsEncoderN (n : ℕ) (hn : 2 ≤ n) (t : LogicUnity.Lanes.AstraA3.Roots) :
    canonicalRange n :=
  rawEncoder n t.rows t.eval.val (RnEncoderRawBLP.roots_hasRankRaw t)
    ((roots_val_lt_svo t).trans_le (smallVeblenOrdinal_le_canonicalAnswer_of_two_le hn))

theorem valueIndex_rootsEncoderN {n : ℕ} (hn : 2 ≤ n) (t : LogicUnity.Lanes.AstraA3.Roots) :
    valueIndex (rootsEncoderN n hn t) = t.eval.val :=
  valueIndex_rawEncoder _ _

theorem rootsEncoderN_hasValueRaw {n : ℕ} (hn : 2 ≤ n) (t : LogicUnity.Lanes.AstraA3.Roots) :
    HasValueRaw n t.rows (rootsEncoderN n hn t) :=
  rawEncoder_hasValueRaw _ _

theorem rootsEncoderN_surj_lt_svo {n : ℕ} (hn : 2 ≤ n) {v : canonicalRange n}
    (hv : valueIndex v < smallVeblenOrdinal) :
    ∃ t : LogicUnity.Lanes.AstraA3.Roots, rootsEncoderN n hn t = v := by
  obtain ⟨t, ht⟩ := (LogicUnity.CrossRepo.local_terminal_iff (valueIndex v)).2 hv
  have hval : t.eval.val = valueIndex v :=
    TrackA.Raw.hasRankRaw_unique (RnEncoderRawBLP.roots_hasRankRaw t) ht
  refine ⟨t, le_antisymm
    ((valueIndex_le_iff _ _).1 (by rw [valueIndex_rootsEncoderN, hval]))
    ((valueIndex_le_iff _ _).1 (by rw [valueIndex_rootsEncoderN, hval]))⟩

/-- Discharges `RnEncoderRawBLP.exists_strictMono_roots_iff n` unconditionally for all `n ≥ 2`
(strengthened to `↔`). -/
theorem exists_strictMono_roots_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ E : LogicUnity.Lanes.AstraA3.Roots → canonicalRange n,
      ∀ t u, t.eval.val < u.eval.val ↔ E t < E u := by
  refine ⟨rootsEncoderN n hn, fun t u => ?_⟩
  rw [← Subtype.coe_lt_coe, ← valueIndex_lt_iff, valueIndex_rootsEncoderN, valueIndex_rootsEncoderN]

/-- **Unconditional `copyWithChild` encoding in `R_n` for every `n ≥ 3`:**
`copyWithChild` (raw rank `smallVeblenOrdinal`) admits a unique canonical `R_n` value satisfying
`HasValueRaw n`, at exact Carlson κ-index `smallVeblenOrdinal`. -/
noncomputable def copyWithChildEncoderN (n : ℕ) (hn : 3 ≤ n) : canonicalRange n :=
  rawEncoder n LogicUnity.Lanes.AstraA.copyWithChild smallVeblenOrdinal
    (by rw [← candidate_eq_smallVeblenOrdinal]; exact LogicUnity.Lanes.AstraA3.raw_Qprime)
    (smallVeblenOrdinal_lt_canonicalAnswer_of_three_le hn)

theorem copyWithChildEncoderN_hasValueRaw {n : ℕ} (hn : 3 ≤ n) :
    HasValueRaw n LogicUnity.Lanes.AstraA.copyWithChild (copyWithChildEncoderN n hn) :=
  rawEncoder_hasValueRaw _ _

theorem valueIndex_copyWithChildEncoderN {n : ℕ} (hn : 3 ≤ n) :
    valueIndex (copyWithChildEncoderN n hn) = smallVeblenOrdinal :=
  valueIndex_rawEncoder _ _

theorem existsUnique_hasValueRaw_copyWithChild_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃! v : canonicalRange n, HasValueRaw n LogicUnity.Lanes.AstraA.copyWithChild v := by
  refine ⟨copyWithChildEncoderN n hn, copyWithChildEncoderN_hasValueRaw hn, ?_⟩
  intro v hv
  have hQ : TrackA.Raw.HasRankRaw LogicUnity.Lanes.AstraA.copyWithChild smallVeblenOrdinal := by
    rw [← candidate_eq_smallVeblenOrdinal]; exact LogicUnity.Lanes.AstraA3.raw_Qprime
  have hvRank : TrackA.Raw.HasRankRaw LogicUnity.Lanes.AstraA.copyWithChild (valueIndex v) :=
    (RnEncoderRawBLP.hasValueRaw_iff (n := n) _ v).1 hv
  have hidx_v : valueIndex v = smallVeblenOrdinal := TrackA.Raw.hasRankRaw_unique hvRank hQ
  have hidx_eq : valueIndex v = valueIndex (copyWithChildEncoderN n hn) :=
    hidx_v.trans (valueIndex_copyWithChildEncoderN hn).symm
  exact le_antisymm ((valueIndex_le_iff _ _).1 hidx_eq.le)
    ((valueIndex_le_iff _ _).1 hidx_eq.symm.le)

/-! ### 5. Concrete `< ε₀` shadow corroboration via `R1Calculator` (`by decide`) -/

section R1ShadowChecks

open R1Calculator

private def nOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def nOmega : ONote := ONote.oadd nOne 1 ONote.zero
private def nOmegaPlus1 : ONote := ONote.oadd nOne 1 nOne
private def nOmegaPowOmega : ONote := ONote.oadd nOmega 1 ONote.zero
private def nOmegaPowOmegaPlusOmegaPlus1 : ONote := ONote.oadd nOmega 1 nOmegaPlus1
private def nOmegaPowOmegaPlusOmegaPlus2 : ONote :=
  ONote.oadd nOmega 1 (ONote.oadd nOne 1 (ONote.oadd ONote.zero 2 ONote.zero))

/-- `<₁`-shadow of `chainValue 2` (`ε₀ · (ω + 1)`): `endpoint ω = ω + 1`. -/
theorem r1_shadow_chain2 :
    endpoint nOmega = nOmegaPlus1 ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaPlus1, by decide⟩ = true := by decide

/-- `<₁`-shadow of `chainValue 3` (`φ(ω, 0, 0) · (ω^ω + ω) + φ(ω, 0, 0)`):
`endpoint (ω^ω) = ω^ω + ω + 1`, `intervalCheck (ω^ω) (ω^ω + ω + 1) = true`, and
`intervalCheck (ω^ω) (ω^ω + ω + 2) = false`. -/
theorem r1_shadow_chain3 :
    endpoint nOmegaPowOmega = nOmegaPowOmegaPlusOmegaPlus1 ∧
      intervalCheck ⟨nOmegaPowOmega, by decide⟩ ⟨nOmegaPowOmegaPlusOmegaPlus1, by decide⟩ = true ∧
      intervalCheck ⟨nOmegaPowOmega, by decide⟩ ⟨nOmegaPowOmegaPlusOmegaPlus2, by decide⟩ = false := by
  decide

end R1ShadowChecks

end LogicUnity.CrossRepo.RnChainSharpHigherTransfer

#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.svoStep_dvd_rowOne_pred
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.svoStep_target_add_le
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.chain_sharp_source_le
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.chain_vertices_sharp_le
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.chainValue_sharp_lower_bound
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.phiOmega00_dvd_rowOne_pred
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.phiOmega00_target_add_le
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.chain2Value_sharp_lower_bound
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.canonicalValue_liftCode
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.canonicalRange_two_subset
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.canonicalRange_two_eq_lt_coreBound
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.valueIndex_lift_eq
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.canonicalAnswer_two_le
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.smallVeblenOrdinal_le_canonicalAnswer_of_two_le
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.coreBound_lt_row3PairValue
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.canonicalAnswer_two_lt_of_three_le
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.smallVeblenOrdinal_lt_canonicalAnswer_of_three_le
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.rootsEncoderN_hasValueRaw
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.rootsEncoderN_surj_lt_svo
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.exists_strictMono_roots_of_two_le
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.copyWithChildEncoderN_hasValueRaw
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.valueIndex_copyWithChildEncoderN
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.existsUnique_hasValueRaw_copyWithChild_of_three_le
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.r1_shadow_chain2
#print axioms LogicUnity.CrossRepo.RnChainSharpHigherTransfer.r1_shadow_chain3
