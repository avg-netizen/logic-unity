import LogicUnity.CrossRepo.RnSharpWilkenLandmarks
import R1Calculator.Correctness

/-!
# General Pure-`R₂` `μ`-Multiplier Theorem Below `Γ₀`, Wilken's `φ(ε₀, 0)` Pattern (`A₂`), and Sharpened `G₀` Landmark (`Γ₀² · ω`)

Unconditionally from `presents (· ≤ 2) false rows` alone (with zero `Wilken2021` or `O13Gain2`
machinery), this module establishes:

1. **General `Σ₂`-reflection on the main `<₁`-line (`ex_reflect_rowOne`)**:
   For any `Ex rows Φ`, if `c < b`, `rows 2 c b`, `y < b`, `Φ c y`, and `u < c`, then there exist
   `c' < c` and `y' < c` with `u < c'`, `rows 1 c' c`, and `Φ c' y'`.
2. **General `<₁`-predecessor divisibility and `Π₂`-target gap for `PatBase`**:
   - `patBase_dvd_rowOne_pred`: if `PatBase rows t k c d`, then `veblen (lvlOrd t k) 0 ∣ w`
     for every `w ≤ c` with `rows 1 w c`.
   - `patBase_target_add_le`: if `PatBase rows t k c d`, `c < b'`, and `rows 2 c b'`, then
     `y + veblen (lvlOrd t k) 0 ≤ b'` for every `y < b'`.
3. **General `μ`-multiplier theorem below `Γ₀` (`patBase_mul_opow_dvd`, `patBase_sharp_source_le`)**:
   - If `PatBase rows t k c d` and every positive `w ≤ c` with `rows 1 w c` satisfies `ω ^ ρ ∣ w`,
     then `ω ^ (ρ + lvlOrd t k) ∣ c`.
   - Taking `ρ = veblen (lvlOrd t k) 0` yields the unconditional pure-`R₂` lower bound matching
     Wilken 2021 §3.1 (`μ_{φ(α, 0)} = ω ^ α` for `α < Γ₀`):
     `veblen (lvlOrd t k) 0 * ω ^ (lvlOrd t k) ∣ c` and `≤ c`.
4. **Wilken 2021 §3.1 line 1226–1229 `φ(ε₀, 0)` pattern `A₂` (`0 <₂ 1 <₁ 2 <₂ 3`)**:
   - Valid 4-point order-2 code `a2Code` (`pattern 2 a2Code`) with canonical value `a2Value`.
   - `φ(ε₀, 0) * ε₀ ∣ c₀`, `φ(ε₀, 0) * (ε₀ + 1) ≤ c₁`, `c₁ + ε₀ * ω ≤ c₂`, `c₂ + ε₀ ≤ c₃`,
     giving `φ(ε₀, 0) * (ε₀ + 1) + ε₀ * (ω + 1) ≤ a2Value` and `φ(ε₀, 0) ≤ valueIndex a2Canon`.
5. **Sharpened `G₀` (`0 <₂ 1 <₁ 2 ∧ 0 <₂ 2`) landmark matching Wilken 2021 §3.1 line 1235's `Γ₀² · ω`**:
   - Every alternating link `α₁ <₂ β₁ <₁ c` below `c` satisfies `Γ₀ * Γ₀ ∣ α₁`.
   - `Γ₀ * Γ₀ * ω ∣ c`, `Γ₀ * Γ₀ * ω ≤ c`, `Γ₀ * Γ₀ * ω + Γ₀ * ω ≤ b`, and
     `Γ₀ * Γ₀ * ω + Γ₀ * (ω + 1) ≤ d ≤ g0Value` (strictly sharpening A-R1133's `Γ₀ · (ω^ω + ω) + Γ₀`).
6. **`R1Calculator` (`by decide`) verification** of `< ε₀` shadows.
-/

namespace LogicUnity.CrossRepo.RnWilkenMuLandmarks

open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open Order (IsSuccLimit)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  ren ren_eval ren_scope eval_congr
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open LogicUnity.CrossRepo.RnGammaZero (GTm val lvlOrd lvlOrd_pos val_pos_of_ne_nil
  PatSucc PatLim Cov PatBase Pat PatBase.lt PatBase.rowOne PatBase.source_pos PatBase.ex
  dom rank patBase_below_of_cov patBase_exists_cov_at wrap_reflect
  veblen_dvd_patBase veblen_le_patBase veblen_le_idxBelow_patBase
  omega0_opow_veblen_of_pos omega0_opow_gamma0 gamma0_eq_nfp
  isSuccLimit_of_rowTwo_left one_add_omega0_mul_of_pos lt_omega0_mul_split level_lt_omega0_mul
  gammaTerm iter_veblen_le_val_gammaTerm AltChain AltChain.lt AltChain.ex
  altChain_patBase g0_alt_chain_reflect g0_exists_altChain
  g0Code g0Value g0Canon exists_g0_of_g0Value)
open LogicUnity.CrossRepo.RnSharpWilkenLandmarks (add_le_of_dvd_lt add_mul_omega0_le_of_step
  add_opow_le_of_cofinal fork_dvd_rowOne_pred fork_target_add_le
  g0_dvd_rowOne_pred g0_target_add_le)
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnCodedMinima (codeValue_eq_canonical codeValue_valueIs)
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnIndexOmegaOmega (idxBelow idxBelow_mono idxBelow_eq_valueIndex)
open scoped Ordinal

variable {rows : Rows}

/-! ### 1. General `Σ₂`-reflection on the main `<₁`-line (`ex_reflect_rowOne`) -/

private def conjFor (f : ℕ → Matrix) : ℕ → Matrix
  | 0 => .le 0 0
  | m + 1 => .conj (conjFor f m) (f m)

private theorem conjFor_scope {f : ℕ → Matrix} {bound m : ℕ}
    (hb : 0 < bound) (hf : ∀ i < m, (f i).inScope bound) :
    (conjFor f m).inScope bound := by
  induction m with
  | zero => exact ⟨hb, hb⟩
  | succ m ih => exact ⟨ih (fun i hi => hf i (by omega)), hf m (by omega)⟩

private theorem conjFor_eval {f : ℕ → Matrix} {m : ℕ} {v : ℕ → Ord} :
    (conjFor f m).eval rows (· ≤ 2) false v ↔ ∀ i < m, (f i).eval rows (· ≤ 2) false v := by
  induction m with
  | zero => simp [conjFor, Matrix.eval]
  | succ m ih =>
    simp only [conjFor, Matrix.eval, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h1 i h
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h m (by omega)⟩

/-- **General `Σ₂`-reflection on the main `<₁`-line.**
If `Φ` is `Ex`-definable (`Σ₁` with witnesses bounded by its second argument), `c < b`,
`rows 2 c b`, `y < b`, `Φ c y`, and `u < c`, then there exist `c' < c` and `y' < c` with
`u < c'`, `rows 1 c' c`, and `Φ c' y'`. -/
theorem ex_reflect_rowOne (hR : presents (· ≤ 2) false rows) {Φ : Ord → Ord → Prop}
    (hΦ : Ex rows Φ) {c b y u : Ord}
    (hcb : c < b) (h2cb : rows 2 c b) (hyb : y < b) (hΦcy : Φ c y) (hu : u < c) :
    ∃ c' y', u < c' ∧ c' < c ∧ y' < c ∧ rows 1 c' c ∧ Φ c' y' := by
  obtain ⟨n, p, hpscope, hpspec⟩ := hΦ
  obtain ⟨v₀, hv₀le, hv₀n, hv₀n1, hpv₀⟩ := (hpspec c y).1 hΦcy
  have h1cb : rows 1 c b := rowOne_of_rowTwo hR h2cb
  have hlimc : IsSuccLimit c := isSuccLimit_of_rowTwo_left hR hcb h2cb
  -- Quantifier blocks `[n + 2, 1]` with 1 parameter `u`:
  -- index 0 = z (inner ∀),
  -- indices 1 .. n = witnesses w_0 .. w_{n-1},
  -- index n + 1 = y', index n + 2 = c',
  -- index n + 3 = u.
  let mat : Matrix :=
    .conj (.neg (.le (n + 2) (n + 3)))
      (.conj (conjFor (fun i => .le (i + 1) (n + 1)) n)
        (.conj (ren (· + 1) p)
          (.neg (.conj (.le (n + 2) 0) (.neg (.row 1 (n + 2) 0))))))
  have hscope : mat.inScope ([n + 2, 1].sum + 1) := by
    have hsum : ([n + 2, 1] : List ℕ).sum + 1 = n + 4 := by simp
    rw [hsum]
    refine ⟨⟨by omega, by omega⟩,
      conjFor_scope (by omega) (fun i hi => ⟨by omega, by omega⟩),
      ren_scope (m := n + 2) (n := n + 4) (fun i hi => by omega) p hpscope,
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
  let v : ℕ → Ord := fun _ => u
  have hv : ∀ i < 1, v i < c := fun _ _ => hu
  let witness : Fin (n + 2) → Ord := fun j => v₀ j.val
  have hwit_lt : ∀ j : Fin (n + 2), witness j < b := by
    intro j
    by_cases hjn : j.val < n
    · exact (hv₀le j.val hjn).trans_lt hyb
    · by_cases hjne : j.val = n
      · simp only [witness, hjne, hv₀n]; exact hyb
      · have hj1 : j.val = n + 1 := by omega
        simp only [witness, hj1, hv₀n1]; exact hcb
  have hsat_b : sigma rows (· ≤ 2) false b mat [n + 2, 1] v := by
    simp only [sigma]
    refine ⟨witness, hwit_lt, ?_⟩
    rintro ⟨w, hw, hnot⟩
    apply hnot
    let env : ℕ → Ord := push 1 w (push (n + 2) witness v)
    have he0 : env 0 = w ⟨0, by omega⟩ := by simp [env, push]
    have he_wit : ∀ j (hj : j < n + 2), env (j + 1) = v₀ j := by
      intro j hj
      simp only [env, push]
      have h1 : ¬ (j + 1 < 1) := by omega
      simp [h1, hj, witness]
    have he_y : env (n + 1) = y := by simpa [hv₀n] using he_wit n (by omega)
    have he_c : env (n + 2) = c := by simpa [hv₀n1] using he_wit (n + 1) (by omega)
    have he_u : env (n + 3) = u := by
      simp [env, push, v]
    change mat.eval rows (· ≤ 2) false env
    simp only [mat, Matrix.eval, conjFor_eval, ren_eval, he0, he_c, he_u, not_le, not_and]
    refine ⟨hu, fun i hi => ?_, ?_, fun hcw h => ?_⟩
    · rw [he_wit i (by omega), he_y]; exact hv₀le i hi
    · exact (eval_congr (m := n + 2) (fun i hi => he_wit i hi) p hpscope).2 hpv₀
    · exact h (by decide) (rowOne_between hR (by decide) hcw (hw ⟨0, by omega⟩).le h1cb)
  have hsat_c : sigma rows (· ≤ 2) false c mat [n + 2, 1] v :=
    (((hR.2 2 (by decide) (by decide) c b).mp h2cb).2 [n + 2, 1] (by simp) 1 mat hscope v hv).mpr hsat_b
  simp only [sigma] at hsat_c
  obtain ⟨a, ha, hall⟩ := hsat_c
  have hstep : ∀ z < c,
      let env := push 1 (fun _ : Fin 1 => z) (push (n + 2) a v)
      mat.eval rows (· ≤ 2) false env := by
    intro z hz
    by_contra hnot
    exact hall ⟨fun _ => z, fun _ => hz, hnot⟩
  let c' : Ord := a ⟨n + 1, by omega⟩
  let y' : Ord := a ⟨n, by omega⟩
  have hc'c : c' < c := ha ⟨n + 1, by omega⟩
  have hy'c : y' < c := ha ⟨n, by omega⟩
  have hstep_at : ∀ z < c,
      u < c' ∧
      (∀ i (hi : i < n), a ⟨i, by omega⟩ ≤ y') ∧
      p.eval rows (· ≤ 2) false (fun i => if h : i < n + 2 then a ⟨i, h⟩ else 0) ∧
      (c' ≤ z → rows 1 c' z) := by
    intro z hz
    have hm := hstep z hz
    let env := push 1 (fun _ : Fin 1 => z) (push (n + 2) a v)
    have he0 : env 0 = z := by simp [env, push]
    have he_a : ∀ j (hj : j < n + 2), env (j + 1) = a ⟨j, hj⟩ := by
      intro j hj
      simp only [env, push]
      have h1 : ¬ (j + 1 < 1) := by omega
      simp [h1, hj]
    have he_u : env (n + 3) = u := by
      simp [env, push, v]
    have he_c' : env (n + 2) = c' := he_a (n + 1) (by omega)
    have he_y' : env (n + 1) = y' := he_a n (by omega)
    change mat.eval rows (· ≤ 2) false env at hm
    simp only [mat, Matrix.eval, conjFor_eval, ren_eval, he0, he_u, he_c', not_le, not_and] at hm
    refine ⟨hm.1, fun i hi => ?_, ?_, fun h => by_contra fun hn => hm.2.2.2 h fun _ => hn⟩
    · have := hm.2.1 i hi
      rwa [he_a i (by omega), he_y'] at this
    · refine (eval_congr (m := n + 2) (fun i hi => ?_) p hpscope).1 hm.2.2.1
      rw [he_a i hi, dif_pos hi]
  have h0 := hstep_at 0 hlimc.bot_lt
  have hΦc'y' : Φ c' y' := by
    rw [hpspec]
    refine ⟨fun i => if h : i < n + 2 then a ⟨i, h⟩ else 0, ?_, ?_, ?_, h0.2.2.1⟩
    · intro i hi; simp [show i < n + 2 by omega]; exact h0.2.1 i hi
    · simp [y']
    · simp [c']
  have h1c'c : rows 1 c' c := by
    refine closed hR c' c hc'c.le fun γ hγ => ?_
    let z := max c' (Order.succ γ)
    have hzc : z < c := max_lt hc'c (hlimc.succ_lt hγ)
    exact ⟨z, (Order.lt_succ γ).trans_le (le_max_right _ _), hzc,
      (hstep_at z hzc).2.2.2 (le_max_left _ _)⟩
  exact ⟨c', y', h0.1, hc'c, hy'c, h1c'c, hΦc'y'⟩

/-! ### 2. General `<₁`-predecessor divisibility, `Π₂`-target gap, and `μ`-multiplier theorem -/

/-- For every `PatBase rows t k c d`, `veblen (lvlOrd t k) 0` divides every `<₁`-predecessor
`w ≤ c` of `c` (including `c` itself). -/
theorem patBase_dvd_rowOne_pred (hR : presents (· ≤ 2) false rows) {t : GTm} {k : ℕ}
    {c d w : Ord} (hP : PatBase rows t k c d) (hwc : w ≤ c) (h1wc : rows 1 w c) :
    veblen (lvlOrd t k) 0 ∣ w := by
  rw [← omega0_opow_veblen_of_pos (lvlOrd_pos t k) 0]
  have h1cd : rows 1 c d := PatBase.rowOne hR hP
  have h1wd : rows 1 w d := (laws hR).trans h1wc h1cd
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  obtain ⟨s, z, hzd, hβs, hCs⟩ := patBase_exists_cov_at hR hP hβ
  have h1cz : rows 1 c z := rowOne_between hR (by decide) hCs.le hzd.le h1cd
  have hPhi : Ex rows (fun u' z' => ∃ x', u' < x' ∧ (Cov rows s x' z' ∧ rows 1 x' z')) :=
    Ex.lt.comp ((RnGammaZero.Cov.ex s).guard (k := 1) (by decide)) (fun _ _ h => h.1.le)
  obtain ⟨z', hz'w, x', hux', hCx', hx'1⟩ :=
    hPhi.reflect hR h1wd hu ⟨z, hzd, c, hu.trans_le hwc, hCs, h1cz⟩
  exact ⟨x', hux', hCx'.le.trans_lt hz'w,
    (opow_dvd_opow ω hβs).trans (rank hR _ s rfl x' z' hx'1 hCx')⟩

/-- For every `PatBase rows t k c d`, if `c < b'` and `rows 2 c b'`, then every `y < b'`
satisfies `y + veblen (lvlOrd t k) 0 ≤ b'`. -/
theorem patBase_target_add_le (hR : presents (· ≤ 2) false rows) {t : GTm} {k : ℕ}
    {c d b' : Ord} (hP : PatBase rows t k c d) (_hcb' : c < b') (h2cb' : rows 2 c b') :
    ∀ y < b', y + veblen (lvlOrd t k) 0 ≤ b' := by
  have hlim : IsSuccLimit (veblen (lvlOrd t k) 0) := by
    rw [← omega0_opow_veblen_of_pos (lvlOrd_pos t k) 0]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (veblen_pos (o := lvlOrd t k) (a := 0)).ne'
  rw [← omega0_opow_veblen_of_pos (lvlOrd_pos t k) 0]
  refine add_opow_le_of_cofinal hlim fun β hβ u hu => ?_
  have h1cd : rows 1 c d := PatBase.rowOne hR hP
  obtain ⟨s, z, hzd, hβs, hCs⟩ := patBase_exists_cov_at hR hP hβ
  have hPhi : Ex rows (fun u' z' => ∃ x', u' < x' ∧ (Cov rows s x' z' ∧ rows 1 x' z')) :=
    Ex.lt.comp ((RnGammaZero.Cov.ex s).guard (k := 1) (by decide)) (fun _ _ h => h.1.le)
  have hcof_c : ∀ v < c, ∃ z' < c, ∃ x', v < x' ∧ Cov rows s x' z' ∧ rows 1 x' z' := by
    intro v hv
    obtain ⟨z', hz'c, x', hvx', hCx', hx'1⟩ := wrap_reflect hR h1cd hzd hCs hv
    exact ⟨z', hz'c, x', hvx', hCx', hx'1⟩
  obtain ⟨z', hz'b', x', hux', hCx', hx'1⟩ := hPhi.lift hR h2cb' hcof_c u hu
  exact ⟨x', hCx'.le.trans_lt hz'b', hux',
    (opow_dvd_opow ω hβs).trans (rank hR _ s rfl x' z' hx'1 hCx')⟩

/-- **General `μ`-multiplier theorem below `Γ₀` (`patBase_mul_opow_dvd`).**
If `PatBase rows t k c d` and every positive `<₁`-predecessor `w ≤ c` of `c` satisfies
`(ω : Ord) ^ ρ ∣ w`, then `(ω : Ord) ^ (ρ + lvlOrd t k) ∣ c`. -/
theorem patBase_mul_opow_dvd (hR : presents (· ≤ 2) false rows) {ρ : Ord} :
    ∀ (α : Ord), ∀ (t : GTm) (k : ℕ), lvlOrd t k = α →
      ∀ {c d : Ord}, PatBase rows t k c d →
        (∀ w ≤ c, 0 < w → rows 1 w c → (ω : Ord) ^ ρ ∣ w) →
        (ω : Ord) ^ (ρ + α) ∣ c := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α IH =>
    intro t k hα c d hP hpred
    cases k with
    | succ k' =>
      obtain ⟨⟨b, hb, hbd⟩, h2cd⟩ := hP
      have hcd : c < d := (PatBase.lt hb).trans hbd
      have hα_eq : ρ + α = (ρ + lvlOrd t k') + 1 := by
        simp only [← hα, lvlOrd, Nat.cast_succ, add_assoc]
      rw [hα_eq]
      refine opow_succ_dvd_of_cofinal fun u hu => ?_
      obtain ⟨c', b', huc', hc'c, _, h1c'c, hPb'⟩ :=
        ex_reflect_rowOne hR (PatBase.ex t k') hcd h2cd hbd hb hu
      have hlt : lvlOrd t k' < α := by
        rw [← hα, lvlOrd, lvlOrd, Nat.cast_succ, ← add_assoc]
        exact Order.lt_add_one_iff.2 le_rfl
      have hpred' : ∀ w ≤ c', 0 < w → rows 1 w c' → (ω : Ord) ^ ρ ∣ w :=
        fun w hwc' hwpos h1wc' =>
          hpred w (hwc'.trans hc'c.le) hwpos ((laws hR).trans h1wc' h1c'c)
      exact ⟨c', huc', hc'c, IH (lvlOrd t k') hlt t k' rfl hPb' hpred'⟩
    | zero =>
      cases t with
      | nil =>
        obtain ⟨hcd, h2cd⟩ := hP
        have hα_eq : α = 1 := by simp [← hα, lvlOrd, val]
        rw [hα_eq]
        refine opow_succ_dvd_of_cofinal fun u hu => ?_
        obtain ⟨c', _, huc', hc'c, _, h1c'c, _⟩ :=
          ex_reflect_rowOne hR Ex.le hcd h2cd hcd (le_rfl : c ≤ c) hu
        have hc'pos : 0 < c' := lt_of_le_of_lt zero_le huc'
        exact ⟨c', huc', hc'c, hpred c' hc'c.le hc'pos h1c'c⟩
      | zeroNode b₁ r₁ =>
        set t₀ : GTm := .zeroNode b₁ r₁
        have ht₀ : t₀ ≠ .nil := by simp [t₀]
        have hcpos : 0 < c := PatBase.source_pos hR hP
        obtain ⟨γ, ⟨hcγ, h2cγ⟩, hCt, h1γd⟩ := hP
        have htpos : (0 : Ord) < val t₀ := val_pos_of_ne_nil ht₀
        have hα_eq : α = ω * val t₀ := by
          rw [← hα]; simp only [lvlOrd, Nat.cast_zero, add_zero]
          exact one_add_omega0_mul_of_pos htpos
        have hγd : γ < d := RnGammaZero.Cov.lt_of_ne_nil ht₀ hCt
        rw [hα_eq]
        refine opow_dvd_of_forall_lt fun δ hδ => ?_
        rcases lt_add_cases hδ with hδρ | ⟨ξ, hξ, rfl⟩
        · have hle : δ + 1 ≤ ρ := Order.add_one_le_of_lt hδρ
          exact (opow_dvd_opow ω hle).trans
            (hpred c le_rfl hcpos ((laws hR).refl c))
        · obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
          obtain ⟨t', d', hα't', ht't, hd'd, hCt'⟩ := dom hR t₀ γ d hCt α' hα'
          obtain ⟨b', _, hPb'⟩ := patBase_below_of_cov hR hcγ hγd h2cγ h1γd hd'd hCt' (m + 1)
          have hlt : lvlOrd t' (m + 1) < α := by
            rw [hα_eq]; exact level_lt_omega0_mul ht't m
          have hdvd := IH (lvlOrd t' (m + 1)) hlt t' (m + 1) rfl hPb' hpred
          have hle : (ω * α' + (m : Ord)) + 1 ≤ lvlOrd t' (m + 1) := by
            have h1 : ω * α' ≤ (1 : Ord) + ω * val t' :=
              (mul_le_mul_right hα't' ω).trans le_add_self
            have h2 : (m : Ord) + 1 = ((m + 1 : ℕ) : Ord) := by norm_cast
            rw [add_assoc, h2, lvlOrd]
            exact add_le_add_left h1 _
          have hle' : ρ + (ω * α' + (m : Ord)) + 1 ≤ ρ + lvlOrd t' (m + 1) := by
            rw [add_assoc]; exact add_le_add_right hle ρ
          exact (opow_dvd_opow ω hle').trans hdvd
      | baseNode t₁ k₁ b₁ r₁ =>
        set t₀ : GTm := .baseNode t₁ k₁ b₁ r₁
        have ht₀ : t₀ ≠ .nil := by simp [t₀]
        have hcpos : 0 < c := PatBase.source_pos hR hP
        obtain ⟨γ, ⟨hcγ, h2cγ⟩, hCt, h1γd⟩ := hP
        have htpos : (0 : Ord) < val t₀ := val_pos_of_ne_nil ht₀
        have hα_eq : α = ω * val t₀ := by
          rw [← hα]; simp only [lvlOrd, Nat.cast_zero, add_zero]
          exact one_add_omega0_mul_of_pos htpos
        have hγd : γ < d := RnGammaZero.Cov.lt_of_ne_nil ht₀ hCt
        rw [hα_eq]
        refine opow_dvd_of_forall_lt fun δ hδ => ?_
        rcases lt_add_cases hδ with hδρ | ⟨ξ, hξ, rfl⟩
        · have hle : δ + 1 ≤ ρ := Order.add_one_le_of_lt hδρ
          exact (opow_dvd_opow ω hle).trans
            (hpred c le_rfl hcpos ((laws hR).refl c))
        · obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
          obtain ⟨t', d', hα't', ht't, hd'd, hCt'⟩ := dom hR t₀ γ d hCt α' hα'
          obtain ⟨b', _, hPb'⟩ := patBase_below_of_cov hR hcγ hγd h2cγ h1γd hd'd hCt' (m + 1)
          have hlt : lvlOrd t' (m + 1) < α := by
            rw [hα_eq]; exact level_lt_omega0_mul ht't m
          have hdvd := IH (lvlOrd t' (m + 1)) hlt t' (m + 1) rfl hPb' hpred
          have hle : (ω * α' + (m : Ord)) + 1 ≤ lvlOrd t' (m + 1) := by
            have h1 : ω * α' ≤ (1 : Ord) + ω * val t' :=
              (mul_le_mul_right hα't' ω).trans le_add_self
            have h2 : (m : Ord) + 1 = ((m + 1 : ℕ) : Ord) := by norm_cast
            rw [add_assoc, h2, lvlOrd]
            exact add_le_add_left h1 _
          have hle' : ρ + (ω * α' + (m : Ord)) + 1 ≤ ρ + lvlOrd t' (m + 1) := by
            rw [add_assoc]; exact add_le_add_right hle ρ
          exact (opow_dvd_opow ω hle').trans hdvd

/-- **Sharp Wilken `μ_{φ(α, 0)} = ω^α` source divisibility for every `PatBase rows t k c d`.** -/
theorem patBase_sharp_source_dvd (hR : presents (· ≤ 2) false rows) {t : GTm} {k : ℕ}
    {c d : Ord} (hP : PatBase rows t k c d) :
    veblen (lvlOrd t k) 0 * (ω : Ord) ^ (lvlOrd t k) ∣ c := by
  have h1 : veblen (lvlOrd t k) 0 * (ω : Ord) ^ (lvlOrd t k) =
      (ω : Ord) ^ (veblen (lvlOrd t k) 0 + lvlOrd t k) := by
    rw [opow_add, omega0_opow_veblen_of_pos (lvlOrd_pos t k) 0]
  rw [h1]
  refine patBase_mul_opow_dvd hR (lvlOrd t k) t k rfl hP fun w hwc _ h1wc => ?_
  rw [omega0_opow_veblen_of_pos (lvlOrd_pos t k) 0]
  exact patBase_dvd_rowOne_pred hR hP hwc h1wc

/-- **Sharp Wilken `μ_{φ(α, 0)} = ω^α` source bound for every `PatBase rows t k c d`.** -/
theorem patBase_sharp_source_le (hR : presents (· ≤ 2) false rows) {t : GTm} {k : ℕ}
    {c d : Ord} (hP : PatBase rows t k c d) :
    veblen (lvlOrd t k) 0 * (ω : Ord) ^ (lvlOrd t k) ≤ c :=
  Ordinal.le_of_dvd (PatBase.source_pos hR hP).ne' (patBase_sharp_source_dvd hR hP)

/-! ### 3. Wilken 2021 §3.1 line 1226–1229: the 4-point `φ(ε₀, 0)` pattern `A₂` (`0 <₂ 1 <₁ 2 <₂ 3`) -/

/-- `val (gammaTerm 1) = ε₀`. -/
theorem val_gammaTerm_one : val (gammaTerm 1) = ε₀ := by
  simp only [gammaTerm, val, add_zero, mul_zero, Nat.cast_zero]

/-- `lvlOrd (gammaTerm 1) 0 = ε₀`. -/
theorem lvlOrd_gammaTerm_one : lvlOrd (gammaTerm 1) 0 = ε₀ := by
  have hopow : (ω : Ord) ^ ε₀ = ε₀ := omega0_opow_veblen_of_pos zero_lt_one 0
  simp only [lvlOrd, Nat.cast_zero, add_zero, val_gammaTerm_one]
  have hlt : (1 : Ord) < (ω : Ord) ^ ε₀ := by
    rw [hopow]
    exact one_lt_omega0.trans (omega0_lt_epsilon 0)
  have h1 : (ω : Ord) * ε₀ = ε₀ := by
    calc (ω : Ord) * ε₀ = (ω : Ord) ^ (1 : Ord) * (ω : Ord) ^ ε₀ := by
          rw [opow_one, hopow]
      _ = (ω : Ord) ^ ((1 : Ord) + ε₀) := (opow_add _ _ _).symm
      _ = (ω : Ord) ^ ε₀ := by
          congr 1; rw [← hopow]; exact add_omega0_opow hlt
      _ = ε₀ := hopow
  rw [h1, ← hopow]
  exact add_omega0_opow hlt

/-- Valid 4-point order-2 code `A₂`: `0 ≤₁ 1 ≤₁ 2 ≤₁ 3`, `0 ≤₂ 1`, `2 ≤₂ 3`
(Wilken 2021 §3.1 line 1226–1229, `β <₂ γ <₁ δ <₂ δ + ε₀`). -/
@[irreducible] def a2Code : ℕ :=
  encodeMatrix 2 4 (fun r i j =>
    match r with
    | 1 => decide (i ≤ j)
    | _ => decide (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)))

theorem a2Code_size : size a2Code = 4 := by
  unfold a2Code; exact size_encodeMatrix _ _ _

theorem a2Code_first {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    rel a2Code 1 i j ↔ i ≤ j := by
  unfold a2Code
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem a2Code_second {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    rel a2Code 2 i j ↔ (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)) := by
  unfold a2Code
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

/-- `a2Code` is a valid order-2 pattern (`pattern 2 a2Code`). -/
theorem a2Code_pattern : pattern 2 a2Code := by
  refine ⟨by rw [a2Code_size]; decide, ?_⟩
  intro r hr x hx y hy z hz
  rw [a2Code_size] at hx hy hz
  have hz0 (a b : ℕ) : rel a2Code 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, a2Code_first hx hx, a2Code_first hx hy,
      a2Code_first hy hz, a2Code_first hx hz, hz0]
    omega
  · simp only [show 1 + 1 = 2 from rfl, a2Code_second hx hx,
      a2Code_second hx hy, a2Code_second hy hz, a2Code_second hx hz,
      a2Code_first hx hy, a2Code_first hy hz]
    interval_cases x <;> interval_cases y <;> interval_cases z <;> simp

/-- The canonical unmarked value `V(A₂)` of the 4-point alternating pattern `0 <₂ 1 <₁ 2 <₂ 3`. -/
noncomputable def a2Value : Ord := canonicalValue 2 a2Code

theorem a2Value_mem : a2Value ∈ canonicalRange 2 :=
  ⟨a2Code, a2Code_pattern, rfl⟩

noncomputable def a2Canon : canonicalRange 2 := ⟨a2Value, a2Value_mem⟩

theorem a2Value_spec (hR : presents (· ≤ 2) false rows) :
    valueIs rows 2 a2Code a2Value := by
  rw [a2Value, ← codeValue_eq_canonical hR a2Code_pattern]
  exact codeValue_valueIs hR a2Code_pattern

theorem exists_a2_of_a2Value (hR : presents (· ≤ 2) false rows) :
    ∃ c₀ c₁ c₂ c₃ : Ord, c₀ < c₁ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧ c₃ ≤ a2Value ∧
      rows 2 c₀ c₁ ∧ rows 1 c₁ c₂ ∧ rows 2 c₂ c₃ := by
  obtain ⟨⟨f, ⟨hf_mono, hf_rel⟩, _, hf_max⟩, -⟩ := a2Value_spec hR
  let i0 : Fin (size a2Code) := ⟨0, by rw [a2Code_size]; decide⟩
  let i1 : Fin (size a2Code) := ⟨1, by rw [a2Code_size]; decide⟩
  let i2 : Fin (size a2Code) := ⟨2, by rw [a2Code_size]; decide⟩
  let i3 : Fin (size a2Code) := ⟨3, by rw [a2Code_size]; decide⟩
  have h01 : f i0 < f i1 := hf_mono (show i0 < i1 by decide)
  have h12 : f i1 < f i2 := hf_mono (show i1 < i2 by decide)
  have h23 : f i2 < f i3 := hf_mono (show i2 < i3 by decide)
  have h2_01 : rows 2 (f i0) (f i1) :=
    hf_rel 2 (by decide) i0 i1 ((a2Code_second (by decide) (by decide)).2 (by decide))
  have h1_12 : rows 1 (f i1) (f i2) :=
    hf_rel 1 (by decide) i1 i2 ((a2Code_first (by decide) (by decide)).2 (by decide))
  have h2_23 : rows 2 (f i2) (f i3) :=
    hf_rel 2 (by decide) i2 i3 ((a2Code_second (by decide) (by decide)).2 (by decide))
  exact ⟨f i0, f i1, f i2, f i3, h01, h12, h23, hf_max ⟨i3, rfl⟩, h2_01, h1_12, h2_23⟩

/-- **Sharp source divisibility for `A₂` (`0 <₂ 1 <₁ 2 <₂ 3`, Wilken 2021 §3.1 line 1226):**
`φ(ε₀, 0) · ε₀ ∣ c₀` and `φ(ε₀, 0) · ε₀ ≤ c₀`. -/
theorem a2_sharp_source_dvd (hR : presents (· ≤ 2) false rows) {c₀ c₁ c₂ c₃ : Ord}
    (h01 : c₀ < c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃)
    (h2_01 : rows 2 c₀ c₁) (h1_12 : rows 1 c₁ c₂) (h2_23 : rows 2 c₂ c₃) :
    veblen ε₀ 0 * ε₀ ∣ c₀ := by
  have hchain : AltChain rows 1 c₀ c₃ := ⟨c₁, ⟨h01, h2_01⟩, c₂, ⟨h12, h1_12⟩, ⟨h23, h2_23⟩⟩
  have hP := (altChain_patBase hR hchain).1
  have hdvd := patBase_sharp_source_dvd hR hP
  have hopow : (ω : Ord) ^ ε₀ = ε₀ := omega0_opow_veblen_of_pos zero_lt_one 0
  rwa [lvlOrd_gammaTerm_one, hopow] at hdvd

theorem a2_sharp_source_le (hR : presents (· ≤ 2) false rows) {c₀ c₁ c₂ c₃ : Ord}
    (h01 : c₀ < c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃)
    (h2_01 : rows 2 c₀ c₁) (h1_12 : rows 1 c₁ c₂) (h2_23 : rows 2 c₂ c₃) :
    veblen ε₀ 0 * ε₀ ≤ c₀ :=
  Ordinal.le_of_dvd (isSuccLimit_of_rowTwo_left hR h01 h2_01).pos.ne'
    (a2_sharp_source_dvd hR h01 h12 h23 h2_01 h1_12 h2_23)

/-- Step `c₁ + ε₀ · ω ≤ c₂` and `c₂ + ε₀ ≤ c₃` for `c₁ < c₂ <₂ c₃`. -/
theorem rowTwo_tail_step_le (hR : presents (· ≤ 2) false rows) {c₁ c₂ c₃ : Ord}
    (h12 : c₁ < c₂) (h23 : c₂ < c₃) (h2_23 : rows 2 c₂ c₃) :
    c₁ + ε₀ * ω ≤ c₂ ∧ c₂ + ε₀ ≤ c₃ := by
  have hveb1 : veblen (((0 : ℕ) : Ord) + 1) 0 = ε₀ := by
    rw [Nat.cast_zero, zero_add]
  have hfork : RnVeblenOmega.ForkPos rows 0 c₂ c₃ := ⟨h23, h2_23⟩
  have hc1_le : c₁ + ε₀ * ω ≤ c₂ := by
    have hstep : ∀ v < c₂, (v = c₁ ∨ ε₀ ∣ v) → ∃ w < c₂, (w = c₁ ∨ ε₀ ∣ w) ∧ v + ε₀ ≤ w := by
      intro v hvc₂ _
      obtain ⟨x₁, _, hvx₁, hx₁c₂, _, h1x₁c₂, _⟩ :=
        ex_reflect_rowOne hR Ex.le h23 h2_23 h23 (le_rfl : c₂ ≤ c₂) hvc₂
      obtain ⟨x₂, _, hx₁x₂, hx₂c₂, _, h1x₂c₂, _⟩ :=
        ex_reflect_rowOne hR Ex.le h23 h2_23 h23 (le_rfl : c₂ ≤ c₂) hx₁c₂
      have hd₁ : ε₀ ∣ x₁ := by
        simpa [hveb1] using fork_dvd_rowOne_pred hR hfork hx₁c₂.le h1x₁c₂
      have hd₂ : ε₀ ∣ x₂ := by
        simpa [hveb1] using fork_dvd_rowOne_pred hR hfork hx₂c₂.le h1x₂c₂
      refine ⟨x₂, hx₂c₂, Or.inr hd₂, ?_⟩
      exact (add_le_add_left hvx₁.le ε₀).trans (add_le_of_dvd_lt hd₁ hd₂ hx₁x₂)
    exact add_mul_omega0_le_of_step h12 (Or.inl rfl) hstep
  have hc2_le : c₂ + ε₀ ≤ c₃ := by
    simpa [hveb1] using fork_target_add_le hR hfork h2_23 c₂ h23
  exact ⟨hc1_le, hc2_le⟩

/-- **Unconditional lower bound on every `A₂` realization (`0 <₂ 1 <₁ 2 <₂ 3`):**
`φ(ε₀, 0) · (ε₀ + 1) + ε₀ · (ω + 1) ≤ c₃`. -/
theorem a2_sharp_top_le (hR : presents (· ≤ 2) false rows) {c₀ c₁ c₂ c₃ : Ord}
    (h01 : c₀ < c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃)
    (h2_01 : rows 2 c₀ c₁) (h1_12 : rows 1 c₁ c₂) (h2_23 : rows 2 c₂ c₃) :
    veblen ε₀ 0 * (ε₀ + 1) + ε₀ * (ω + 1) ≤ c₃ := by
  have hchain : AltChain rows 1 c₀ c₃ := ⟨c₁, ⟨h01, h2_01⟩, c₂, ⟨h12, h1_12⟩, ⟨h23, h2_23⟩⟩
  have hP := (altChain_patBase hR hchain).1
  have hc0 : veblen ε₀ 0 * ε₀ ≤ c₀ := a2_sharp_source_le hR h01 h12 h23 h2_01 h1_12 h2_23
  have hc1_step : c₀ + veblen ε₀ 0 ≤ c₁ := by
    have := patBase_target_add_le hR hP h01 h2_01 c₀ h01
    rwa [lvlOrd_gammaTerm_one] at this
  have hc1 : veblen ε₀ 0 * (ε₀ + 1) ≤ c₁ := by
    calc veblen ε₀ 0 * (ε₀ + 1)
        = veblen ε₀ 0 * ε₀ + veblen ε₀ 0 := by rw [mul_add, mul_one]
      _ ≤ c₀ + veblen ε₀ 0 := add_le_add_left hc0 _
      _ ≤ c₁ := hc1_step
  obtain ⟨hc2_step, hc3_step⟩ := rowTwo_tail_step_le hR h12 h23 h2_23
  calc veblen ε₀ 0 * (ε₀ + 1) + ε₀ * (ω + 1)
      = (veblen ε₀ 0 * (ε₀ + 1) + ε₀ * ω) + ε₀ := by rw [mul_add ε₀, mul_one, ← add_assoc]
    _ ≤ (c₁ + ε₀ * ω) + ε₀ := add_le_add_left (add_le_add_left hc1 _) _
    _ ≤ c₂ + ε₀ := add_le_add_left hc2_step _
    _ ≤ c₃ := hc3_step

/-- **`φ(ε₀, 0) · (ε₀ + 1) + ε₀ · (ω + 1) ≤ V(A₂)` unconditionally.** -/
theorem a2_sharp_lower_bound :
    veblen ε₀ 0 * (ε₀ + 1) + ε₀ * (ω + 1) ≤ a2Value := by
  have hR := RnWilken313.presents_rows
  obtain ⟨c₀, c₁, c₂, c₃, h01, h12, h23, hle, h2_01, h1_12, h2_23⟩ := exists_a2_of_a2Value hR
  exact (a2_sharp_top_le hR h01 h12 h23 h2_01 h1_12 h2_23).trans hle

/-- **`φ(ε₀, 0) ≤ valueIndex (V(A₂))` unconditionally.** -/
theorem veblen_eps0_le_valueIndex_a2 : veblen ε₀ 0 ≤ valueIndex a2Canon := by
  have hR := RnWilken313.presents_rows
  obtain ⟨c₀, c₁, c₂, c₃, h01, h12, h23, hle, h2_01, h1_12, h2_23⟩ := exists_a2_of_a2Value hR
  have hchain : AltChain RnWilken313.rows 1 c₀ c₃ :=
    ⟨c₁, ⟨h01, h2_01⟩, c₂, ⟨h12, h1_12⟩, ⟨h23, h2_23⟩⟩
  have hP := (altChain_patBase hR hchain).1
  have hc0v : c₀ < a2Value := (h01.trans (h12.trans h23)).trans_le hle
  have hc0cb : c₀ < coreBound := hc0v.trans (canonical_lt_coreBound a2Canon)
  have hidx := veblen_le_idxBelow_patBase hR hc0cb hP
  rw [lvlOrd_gammaTerm_one] at hidx
  exact hidx.trans ((idxBelow_mono hc0v.le).trans_eq (idxBelow_eq_valueIndex a2Canon))

/-! ### 4. Sharpening `G₀` (`0 <₂ 1 <₁ 2 ∧ 0 <₂ 2`) to Wilken 2021 §3.1 line 1235's `Γ₀² · ω` -/

/-- In any `G₀`-configuration (`c <₂ b <₁ d ∧ c <₂ d`), every alternating link
`α₁ <₂ β₁ <₁ c` below `c` satisfies `Γ₀ * Γ₀ ∣ α₁`. -/
theorem g0_alt_link_dvd_gamma0_sq (hR : presents (· ≤ 2) false rows) {c b d α₁ β₁ : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d)
    (hα₁β₁ : α₁ < β₁) (hβ₁c : β₁ < c) (h2α₁β₁ : rows 2 α₁ β₁) (h1β₁c : rows 1 β₁ c) :
    (Γ₀ : Ord) * Γ₀ ∣ α₁ := by
  have hsq : (Γ₀ : Ord) * Γ₀ = (ω : Ord) ^ ((Γ₀ : Ord) + Γ₀) := by
    rw [opow_add, omega0_opow_gamma0]
  rw [hsq]
  have h1α₁c : rows 1 α₁ c := (laws hR).trans (rowOne_of_rowTwo hR h2α₁β₁) h1β₁c
  have hpred : ∀ w ≤ α₁, 0 < w → rows 1 w α₁ → (ω : Ord) ^ (Γ₀ : Ord) ∣ w := by
    intro w hw _ h1w
    rw [omega0_opow_gamma0]
    exact g0_dvd_rowOne_pred hR hcb hbd h2cb h1bd h2cd
      (hw.trans (hα₁β₁.trans hβ₁c).le) ((laws hR).trans h1w h1α₁c)
  refine opow_dvd_of_forall_lt fun δ hδ => ?_
  rcases lt_add_cases hδ with hδg | ⟨ξ, hξ, rfl⟩
  · have hle : δ + 1 ≤ (Γ₀ : Ord) := Order.add_one_le_of_lt hδg
    exact (opow_dvd_opow ω hle).trans
      (hpred α₁ le_rfl (isSuccLimit_of_rowTwo_left hR hα₁β₁ h2α₁β₁).pos ((laws hR).refl α₁))
  · rw [Ordinal.gamma_zero_eq_nfp] at hξ
    obtain ⟨n, hn⟩ := lt_nfp_iff.1 hξ
    obtain ⟨α', β', hβ₁α', hβ'c, hchain, _⟩ :=
      g0_exists_altChain hR hcb hbd h2cb h1bd h2cd n β₁ hβ₁c
    have h1β₁α' : rows 1 β₁ α' :=
      rowOne_between hR (by decide) hβ₁α'.le ((AltChain.lt hchain).trans hβ'c).le h1β₁c
    have hchain' : AltChain rows (n + 1) α₁ β' :=
      ⟨β₁, ⟨hα₁β₁, h2α₁β₁⟩, α', ⟨hβ₁α', h1β₁α'⟩, hchain⟩
    have hP := (altChain_patBase hR hchain').1
    have hdvd := patBase_mul_opow_dvd hR (lvlOrd (gammaTerm (n + 1)) 0)
      (gammaTerm (n + 1)) 0 rfl hP hpred
    have hξ_lt : ξ < lvlOrd (gammaTerm (n + 1)) 0 := by
      have h1 : ξ < val (gammaTerm n) := hn.trans_le (iter_veblen_le_val_gammaTerm n)
      have h2 : val (gammaTerm n) ≤ val (gammaTerm (n + 1)) := by
        simp only [gammaTerm, val, add_zero]
        have hle : val (gammaTerm n) ≤ lvlOrd (gammaTerm n) 0 := by
          simp only [lvlOrd, Nat.cast_zero, add_zero]
          exact (Ordinal.le_mul_right (val (gammaTerm n)) omega0_pos).trans le_add_self
        exact hle.trans (left_le_veblen _ 0)
      have h3 : val (gammaTerm (n + 1)) ≤ lvlOrd (gammaTerm (n + 1)) 0 := by
        simp only [lvlOrd, Nat.cast_zero, add_zero]
        exact (Ordinal.le_mul_right _ omega0_pos).trans le_add_self
      exact h1.trans_le (h2.trans h3)
    have hle : (Γ₀ : Ord) + ξ + 1 ≤ (Γ₀ : Ord) + lvlOrd (gammaTerm (n + 1)) 0 := by
      rw [add_assoc]
      exact add_le_add_right (Order.add_one_le_of_lt hξ_lt) _
    exact (opow_dvd_opow ω hle).trans hdvd

/-- **Sharp Wilken 2021 §3.1 line 1235 source divisibility for `G₀` (`0 <₂ 1 <₁ 2 ∧ 0 <₂ 2`):**
`Γ₀² · ω ∣ c` unconditionally. -/
theorem g0_gamma0_sq_mul_omega_dvd (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) * Γ₀ * ω ∣ c := by
  have heq : (Γ₀ : Ord) * Γ₀ * ω = (ω : Ord) ^ (((Γ₀ : Ord) + Γ₀) + 1) := by
    rw [opow_add, opow_add, opow_one, omega0_opow_gamma0]
  rw [heq]
  refine opow_succ_dvd_of_cofinal fun u hu => ?_
  obtain ⟨α₁, β₁, huα₁, hα₁β₁, hβ₁c, h2α₁β₁, h1β₁c⟩ :=
    g0_alt_chain_reflect hR hcb hbd h2cb h1bd h2cd hu
  have hdvd := g0_alt_link_dvd_gamma0_sq hR hcb hbd h2cb h1bd h2cd hα₁β₁ hβ₁c h2α₁β₁ h1β₁c
  rw [show (Γ₀ : Ord) * Γ₀ = (ω : Ord) ^ ((Γ₀ : Ord) + Γ₀) by rw [opow_add, omega0_opow_gamma0]] at hdvd
  exact ⟨α₁, huα₁, hα₁β₁.trans hβ₁c, hdvd⟩

/-- **Sharp Wilken 2021 §3.1 line 1235 source bound for `G₀`:** `Γ₀² · ω ≤ c` unconditionally. -/
theorem g0_gamma0_sq_mul_omega_le (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) * Γ₀ * ω ≤ c :=
  Ordinal.le_of_dvd (isSuccLimit_of_rowTwo_left hR hcb h2cb).pos.ne'
    (g0_gamma0_sq_mul_omega_dvd hR hcb hbd h2cb h1bd h2cd)

/-- **Sharpened `G₀` mid-point bound:** `Γ₀² · ω + Γ₀ · ω ≤ b`. -/
theorem g0_sharp_mid_le_v2 (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) * Γ₀ * ω + Γ₀ * ω ≤ b := by
  have hc : (Γ₀ : Ord) * Γ₀ * ω ≤ c := g0_gamma0_sq_mul_omega_le hR hcb hbd h2cb h1bd h2cd
  have hcb_step : c + (Γ₀ : Ord) * ω ≤ b := by
    have hstep : ∀ v < b, (v = c ∨ (c < v ∧ rows 2 c v)) →
        ∃ w < b, (w = c ∨ (c < w ∧ rows 2 c w)) ∧ v + Γ₀ ≤ w := by
      intro v hvb _
      obtain ⟨w, hwb, hvw, hcw, h2cw⟩ :=
        RnGammaZero.exists_rowTwo_between_of_rowOne_above hR hcb hbd h2cb h1bd hvb
      exact ⟨w, hwb, Or.inr ⟨hcw, h2cw⟩,
        g0_target_add_le hR hcb hbd h2cb h1bd h2cd h2cw v hvw⟩
    exact add_mul_omega0_le_of_step hcb (Or.inl rfl) hstep
  exact (add_le_add_left hc _).trans hcb_step

/-- **Sharpened `G₀` top-point bound:** `Γ₀² · ω + Γ₀ · (ω + 1) ≤ d`. -/
theorem g0_sharp_top_le_v2 (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) * Γ₀ * ω + Γ₀ * (ω + 1) ≤ d := by
  have hb := g0_sharp_mid_le_v2 hR hcb hbd h2cb h1bd h2cd
  have hbd_step := g0_target_add_le hR hcb hbd h2cb h1bd h2cd h2cd b hbd
  calc (Γ₀ : Ord) * Γ₀ * ω + Γ₀ * (ω + 1)
      = ((Γ₀ : Ord) * Γ₀ * ω + Γ₀ * ω) + Γ₀ := by rw [mul_add, mul_one, ← add_assoc]
    _ ≤ b + Γ₀ := add_le_add_left hb _
    _ ≤ d := hbd_step

/-- **`Γ₀² · ω + Γ₀ · (ω + 1) ≤ V(G₀)` unconditionally** (sharpening A-R1133's `Γ₀ · (ω^ω + ω) + Γ₀`). -/
theorem g0_sharp_lower_bound_v2 :
    (Γ₀ : Ord) * Γ₀ * ω + Γ₀ * (ω + 1) ≤ g0Value := by
  obtain ⟨c, b, d, hcb, hbd, hd, h2cb, h1bd, h2cd⟩ :=
    exists_g0_of_g0Value RnWilken313.presents_rows
  exact (g0_sharp_top_le_v2 RnWilken313.presents_rows hcb hbd h2cb h1bd h2cd).trans hd

/-! ### 5. `R1Calculator` (`by decide`) verification of `< ε₀` shadows -/

section R1ShadowChecks

open R1Calculator

private def nOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def nTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def nOmega : ONote := ONote.oadd nOne 1 ONote.zero
private def nOmegaPlus1 : ONote := ONote.oadd nOne 1 nOne
private def nOmegaPlus2 : ONote := ONote.oadd nOne 1 nTwo
private def nOmegaPlus3 : ONote := ONote.oadd nOne 1 (ONote.oadd ONote.zero 3 ONote.zero)
private def nThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def nOmegaSq : ONote := ONote.oadd nTwo 1 ONote.zero
private def nOmegaSqPlus2 : ONote := ONote.oadd nTwo 1 nTwo
private def nOmegaSqPlus3 : ONote := ONote.oadd nTwo 1 nThree
private def nOmegaPowOmegaPlus1 : ONote := ONote.oadd nOmegaPlus1 1 ONote.zero
private def nOmegaPowOmegaPlus1End : ONote := ONote.oadd nOmegaPlus1 1 nOmegaPlus2
private def nOmegaPowOmegaPlus1Next : ONote := ONote.oadd nOmegaPlus1 1 nOmegaPlus3
private def nOmegaPowOmegaSq : ONote := ONote.oadd nOmegaSq 1 ONote.zero
private def nOmegaPowOmegaSqEnd : ONote := ONote.oadd nOmegaSq 1 nOmegaSqPlus2
private def nOmegaPowOmegaSqNext : ONote := ONote.oadd nOmegaSq 1 nOmegaSqPlus3

/-- `<₁`-shadow at `ω^(ω+1)`: `endpoint (ω^(ω+1)) = ω^(ω+1) + ω + 2`. -/
theorem r1_shadow_omega_pow_omega_succ :
    endpoint nOmegaPowOmegaPlus1 = nOmegaPowOmegaPlus1End ∧
      intervalCheck ⟨nOmegaPowOmegaPlus1, by decide⟩ ⟨nOmegaPowOmegaPlus1End, by decide⟩ = true ∧
      intervalCheck ⟨nOmegaPowOmegaPlus1, by decide⟩ ⟨nOmegaPowOmegaPlus1Next, by decide⟩ = false := by
  decide

/-- `<₁`-shadow at `ω^(ω²)`: `endpoint (ω^(ω²)) = ω^(ω²) + ω² + 2`. -/
theorem r1_shadow_omega_pow_omega_sq :
    endpoint nOmegaPowOmegaSq = nOmegaPowOmegaSqEnd ∧
      intervalCheck ⟨nOmegaPowOmegaSq, by decide⟩ ⟨nOmegaPowOmegaSqEnd, by decide⟩ = true ∧
      intervalCheck ⟨nOmegaPowOmegaSq, by decide⟩ ⟨nOmegaPowOmegaSqNext, by decide⟩ = false := by
  decide

end R1ShadowChecks

end LogicUnity.CrossRepo.RnWilkenMuLandmarks

#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.ex_reflect_rowOne
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.patBase_dvd_rowOne_pred
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.patBase_target_add_le
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.patBase_mul_opow_dvd
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.patBase_sharp_source_dvd
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.patBase_sharp_source_le
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.a2Code_pattern
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.a2_sharp_source_dvd
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.a2_sharp_source_le
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.a2_sharp_top_le
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.a2_sharp_lower_bound
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.veblen_eps0_le_valueIndex_a2
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.g0_alt_link_dvd_gamma0_sq
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.g0_gamma0_sq_mul_omega_dvd
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.g0_gamma0_sq_mul_omega_le
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.g0_sharp_mid_le_v2
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.g0_sharp_top_le_v2
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.g0_sharp_lower_bound_v2
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.r1_shadow_omega_pow_omega_succ
#print axioms LogicUnity.CrossRepo.RnWilkenMuLandmarks.r1_shadow_omega_pow_omega_sq
