import LogicUnity.CrossRepo.RnSharpWilkenLandmarks

/-!
# Sharp Wilken 2021 §3.1 Lower Bounds for `G₀`, `E₄`, and `AltChain` in Pure `R₂`

Unconditionally from `presents (· ≤ 2) false rows` alone (with zero `sorry`, zero `native_decide`,
and only standard axioms `[propext, Classical.choice, Quot.sound]`), this module closes the
multiplicative gap left by `RnSharpWilkenLandmarks` (`A-R1133`) for `G₀` (`Γ₀ · (ω^ω + ω) + Γ₀`
vs. Wilken 2021 §3.1 line 1230–1235 `Γ₀² · (ω + 1) + Γ₀`) and establishes the exact Wilken 2021
§3.1 landmark lower bounds for `E₄` (`0 <₂ 1 <₁ 2 <₂ 3`, line 1226–1228) and general `PatBase`,
`Cov`, and `AltChain` configurations:

1. **General `Σ₂` and 2-parameter `Σ₁` reflection for `Ex rows`** (`Ex.reflect_rowOne_pred`,
   `Ex.reflect_rowTwo_cov`): reflects any existential pattern `Φ c b₀` across `c <₂ d` to
   `c' < c` with `rows 1 c' c`, and reflects any `c <₂ b <₁ z` with `Φ b z` across `b <₁ d`
   to `b' < b` with `c <₂ b'`.
2. **`D`-scaled `PatBase` source engine (`patBase_add_mul_opow_le`)**:
   If `PatBase rows t k c d` and `D > 0` divides every positive `<₁`-predecessor of `c`, then
   `u + D * ω ^ (lvlOrd t k) ≤ c` for every `u < c`, hence `D * ω ^ (lvlOrd t k) ∣ c`.
3. **`D`-scaled `Cov` target engine (`cov_target_add_mul_opow_le`)**:
   If every `b'` with `rows 2 c b'` satisfies `∀ y < b', y + D ≤ b'`, and `c <₂ b`, `rows 1 b d`,
   `Cov rows t b d`, then `y + D * ω ^ (val t) ≤ b` for every `y < b`.
4. **Exact Wilken 2021 §3.1 `E₄` (`0 <₂ 1 <₁ 2 <₂ 3`) and `AltChain` landmarks**:
   - `e4_source_le`: `φ(ε₀, 0) · ε₀ ≤ x₀` (and `∣ x₀`).
   - `e4_mid1_le`: `φ(ε₀, 0) · ε₀ · 2 ≤ x₁` (`β + β`).
   - `e4_mid2_le`: `φ(ε₀, 0) · ε₀ · 2 + ε₀ · ω ≤ x₂` (`γ + ε₀ · ω`).
   - `e4_top_le`: `φ(ε₀, 0) · ε₀ · 2 + ε₀ · (ω + 1) ≤ x₃` (`δ + ε₀`).
   - `veblen_eps0_zero_le_valueIndex_e4` and `e4_exact_wilken_lower_bound`:
     `φ(ε₀, 0) ≤ ι(V(E₄))` and `φ(ε₀, 0) · ε₀ · 2 + ε₀ · (ω + 1) ≤ V(E₄)`.
   - `altChain_source_le`: general `(n + 1)`-link alternating chain lower bound.
5. **Exact Wilken 2021 §3.1 `G₀` (`c <₂ b <₁ d ∧ c <₂ d`) landmarks**:
   - `g0_gamma0_sq_dvd_mainLine`: every `<₂`-pair `α <₂ β` on the main line below `c` satisfies
     `Γ₀² ∣ α` (matching Wilken line 1234 `α₁ = ν_{Γ₀}^{Γ₀} = Γ₀²`).
   - `g0_sharp_source_gamma0_sq_mul_omega0`: `Γ₀² · ω ≤ c` and `Γ₀² · ω ∣ c`.
   - `g0_sharp_mid_gamma0_sq`: `Γ₀² · (ω + 1) ≤ b`.
   - `g0_sharp_top_gamma0_sq`: `Γ₀² · (ω + 1) + Γ₀ ≤ d`.
   - `g0_exact_wilken_lower_bound`: `Γ₀² · (ω + 1) + Γ₀ ≤ V(G₀)`.
6. **`R1Calculator` (`by decide`) verification** of `< ε₀` shadows of the offsets.

*Scope note*: All main inequalities below are unconditional **lower bounds**. Matching upper
bounds (which would upgrade `≤` to `=`, e.g. `V(E₄) = φ(ε₀, 0) · ε₀ · 2 + ε₀ · (ω + 1)` and
`V(G₀) = Γ₀² · (ω + 1) + Γ₀`) are not proved here.
-/

namespace LogicUnity.CrossRepo.RnSharpGammaZero

open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  ren ren_eval ren_scope eval_congr
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open LogicUnity.CrossRepo.RnVeblenOmega (ForkPos)
open LogicUnity.CrossRepo.RnGammaZero (GTm PatBase PatBase.ex PatBase.lt PatBase.rowOne
  PatBase.source_pos Cov Cov.ex Cov.le Cov.lt_of_ne_nil dom rank
  patBase_exists_cov_at patBase_below_of_cov veblen_dvd_patBase veblen_le_idxBelow_patBase
  lvlOrd lvlOrd_pos level_lt_omega0_mul one_add_omega0_mul_of_pos lt_omega0_mul_split
  val_pos_of_ne_nil omega0_opow_gamma0 omega0_opow_veblen_of_pos
  gammaTerm iter_veblen_le_val_gammaTerm
  AltChain AltChain.lt AltChain.ex altChain_patBase g0_alt_chain_reflect g0_exists_altChain
  g0Code g0Code_pattern g0Value g0Canon exists_g0_of_g0Value)
open LogicUnity.CrossRepo.RnSharpWilkenLandmarks (add_le_of_dvd_lt add_mul_omega0_le_of_step
  add_opow_le_of_cofinal isSuccLimit_veblen_of_pos isSuccLimit_gamma0
  forkPos_add_mul_opow_le fork_dvd_rowOne_pred fork_target_add_le
  g0_dvd_rowOne_pred g0_target_add_le)
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnCodedMinima (codeValue_eq_canonical codeValue_valueIs)
open LogicUnity.CrossRepo.RnIndexOmegaOmega (idxBelow_mono idxBelow_eq_valueIndex)

variable {rows : Rows}

/-! ### 1. Ordinal divisibility helper and general `Σ₂`/`Σ₁` reflection for `Ex rows` -/

private theorem inScope_mono {m n : ℕ} (h : m ≤ n) : ∀ (p : Matrix), p.inScope m → p.inScope n
  | .eqn _ _, ⟨h1, h2⟩ => ⟨h1.trans_le h, h2.trans_le h⟩
  | .le _ _, ⟨h1, h2⟩ => ⟨h1.trans_le h, h2.trans_le h⟩
  | .row _ _ _, ⟨h1, h2⟩ => ⟨h1.trans_le h, h2.trans_le h⟩
  | .add _ _ _, ⟨h1, h2, h3⟩ => ⟨h1.trans_le h, h2.trans_le h, h3.trans_le h⟩
  | .neg q, hp => inScope_mono h q hp
  | .conj q r, ⟨hp, hq⟩ => ⟨inScope_mono h q hp, inScope_mono h r hq⟩

private def conjRange (f : ℕ → Matrix) : ℕ → Matrix
  | 0 => .le 0 0
  | m + 1 => .conj (conjRange f m) (f m)

private theorem conjRange_scope {f : ℕ → Matrix} {bound : ℕ} (hb : 0 < bound) (m : ℕ)
    (hf : ∀ i < m, (f i).inScope bound) :
    (conjRange f m).inScope bound := by
  induction m with
  | zero => exact ⟨hb, hb⟩
  | succ m ih => exact ⟨ih (fun i hi => hf i (by omega)), hf m (by omega)⟩

private theorem conjRange_eval {f : ℕ → Matrix} {m : ℕ} {v : ℕ → Ord} :
    (conjRange f m).eval rows (· ≤ 2) false v ↔
      ∀ i < m, (f i).eval rows (· ≤ 2) false v := by
  induction m with
  | zero => simp [conjRange, Matrix.eval]
  | succ m ih =>
    simp only [conjRange, Matrix.eval, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h1 i h
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h m (by omega)⟩

/-- If `0 < α` and `∀ u < c, u + α ≤ c`, then `α ∣ c`. -/
theorem dvd_of_forall_add_le {α c : Ord} (hα : 0 < α) (h : ∀ u < c, u + α ≤ c) : α ∣ c := by
  have hmod : c % α = 0 := by
    by_contra hne
    have hpos : 0 < c % α := bot_lt_iff_ne_bot.2 hne
    have hlt : α * (c / α) < c := by
      conv_rhs => rw [← Ordinal.div_add_mod c α]
      simpa using (add_lt_add_iff_left (α * (c / α))).2 hpos
    have hstep : α * (c / α) + α ≤ c := h _ hlt
    have hmod_lt : c % α < α := Ordinal.mod_lt c hα.ne'
    have hlt2 : c < α * (c / α) + α := by
      conv_lhs => rw [← Ordinal.div_add_mod c α]
      exact (add_lt_add_iff_left _).2 hmod_lt
    exact (not_le.2 hlt2) hstep
  refine ⟨c / α, ?_⟩
  conv_lhs => rw [← Ordinal.div_add_mod c α, hmod, add_zero]

/-- General `Σ₂`-reflection of any existential predicate `Φ` (`Ex rows Φ`) across `c <₂ d`
with `<₁`-predecessor closure `rows 1 c' c`. -/
theorem ex_reflect_rowOne_pred (hR : presents (· ≤ 2) false rows) {Φ : Ord → Ord → Prop}
    (hΦ : Ex rows Φ) {c d b₀ u : Ord}
    (hcd : c < d) (h2cd : rows 2 c d) (hb₀ : b₀ < d) (hΦb₀ : Φ c b₀) (hu : u < c) :
    ∃ c' < c, ∃ b' < c, u < c' ∧ rows 1 c' c ∧ Φ c' b' := by
  obtain ⟨n, p, hps, hp⟩ := hΦ
  have h1cd : rows 1 c d := rowOne_of_rowTwo hR h2cd
  have hlimc : Order.IsSuccLimit c :=
    Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcd h2cd
  -- Quantifier blocks `[n + 2, 1]` with 1 parameter `u`:
  -- index 0 = z (universal), indices 1..n = w_0..w_{n-1}, index n+1 = b',
  -- index n+2 = c', index n+3 = u.
  let mat : Matrix :=
    .conj (.neg (.le (n + 2) (n + 3)))
      (.conj (conjRange (fun i => .le (i + 1) (n + 1)) n)
        (.conj (ren (· + 1) p)
          (.neg (.conj (.le (n + 2) 0) (.neg (.row 1 (n + 2) 0))))))
  have hscope : mat.inScope ([n + 2, 1].sum + 1) := by
    have hsum : ([n + 2, 1] : List ℕ).sum + 1 = n + 4 := by simp
    rw [hsum]
    refine ⟨⟨by omega, by omega⟩,
      conjRange_scope (by omega) n (fun i hi => ⟨by omega, by omega⟩),
      ren_scope (fun i hi => by omega) p hps,
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
  let v : ℕ → Ord := fun _ => u
  have hv : ∀ i < 1, v i < c := fun _ _ => hu
  obtain ⟨w, hw_le, hw_n, hw_n1, hw_p⟩ := (hp c b₀).1 hΦb₀
  let wit : Fin (n + 2) → Ord := fun i => w i.val
  have hsat_d : sigma rows (· ≤ 2) false d mat [n + 2, 1] v := by
    simp only [sigma]
    refine ⟨wit, ?_, ?_⟩
    · intro i
      rcases Nat.lt_or_ge i.val n with h | h
      · exact (hw_le i.val h).trans_lt hb₀
      · rcases Nat.eq_or_lt_of_le h with h' | h'
        · simp only [wit, ← h', hw_n]; exact hb₀
        · have heq : i.val = n + 1 := by omega
          simp only [wit, heq, hw_n1]; exact hcd
    · rintro ⟨z, hz, hnot⟩
      apply hnot
      let env : ℕ → Ord := fun i =>
        if h : i < 1 then z ⟨i, h⟩
        else if h' : i - 1 < n + 2 then wit ⟨i - 1, h'⟩
        else v (i - 1 - (n + 2))
      have he0 : env 0 = z 0 := by simp [env]
      have heu : env (n + 3) = u := by
        simp [env, v]
      have hew : ∀ i < n + 2, env (i + 1) = w i := by
        intro i hi
        simp [env, hi, wit]
      change mat.eval rows (· ≤ 2) false env
      simp only [mat, Matrix.eval, conjRange_eval, ren_eval, he0, heu,
        hew (n + 1) (by omega), hw_n1, not_le, not_and]
      refine ⟨hu, fun i hi => ?_, ?_, fun hle h =>
        h (by decide) (rowOne_between hR (by decide) hle (hz 0).le h1cd)⟩
      · rw [hew i (by omega), hew n (by omega), hw_n]
        exact hw_le i hi
      · exact (eval_congr (fun i hi => (hew i hi).symm) p hps).1 hw_p
  have hsat_c : sigma rows (· ≤ 2) false c mat [n + 2, 1] v :=
    (((hR.2 2 (by decide) (by decide) c d).mp h2cd).2 [n + 2, 1] (by simp) 1 mat hscope v hv).mpr
      hsat_d
  simp only [sigma] at hsat_c
  obtain ⟨a, ha, hall⟩ := hsat_c
  have hstep : ∀ z < c,
      u < a ⟨n + 1, by omega⟩ ∧
      (∀ i (hi : i < n), a ⟨i, by omega⟩ ≤ a ⟨n, by omega⟩) ∧
      p.eval rows (· ≤ 2) false (fun i => if h : i < n + 2 then a ⟨i, h⟩ else u) ∧
      (a ⟨n + 1, by omega⟩ ≤ z → rows 1 (a ⟨n + 1, by omega⟩) z) := by
    intro z hz
    by_contra hbad
    apply hall
    refine ⟨fun _ => z, fun _ => hz, ?_⟩
    let env : ℕ → Ord := fun i =>
      if h : i < 1 then z
      else if h' : i - 1 < n + 2 then a ⟨i - 1, h'⟩
      else v (i - 1 - (n + 2))
    have he0 : env 0 = z := by simp [env]
    have heu : env (n + 3) = u := by
      simp [env, v]
    have hea : ∀ i (hi : i < n + 2), env (i + 1) = a ⟨i, hi⟩ := by
      intro i hi
      simp [env, hi]
    change ¬ mat.eval rows (· ≤ 2) false env
    intro hm
    apply hbad
    simp only [mat, Matrix.eval, conjRange_eval, ren_eval, he0, heu,
      hea (n + 1) (by omega), not_le, not_and] at hm
    refine ⟨hm.1, fun i hi => ?_, ?_, fun hle => by
      by_contra hnr
      exact hm.2.2.2 hle (fun _ => hnr)⟩
    · have := hm.2.1 i hi
      rwa [hea i (by omega), hea n (by omega)] at this
    · refine (eval_congr (fun i hi => ?_) p hps).1 hm.2.2.1
      simp only [hea i hi, hi, dite_true]
  have h0 := hstep (a ⟨n + 1, by omega⟩) (ha ⟨n + 1, by omega⟩)
  have h1c'c : rows 1 (a ⟨n + 1, by omega⟩) c := by
    refine closed hR (a ⟨n + 1, by omega⟩) c (ha ⟨n + 1, by omega⟩).le fun γ hγ => ?_
    let z := max (a ⟨n + 1, by omega⟩) (Order.succ γ)
    have hzc : z < c := max_lt (ha ⟨n + 1, by omega⟩) (hlimc.succ_lt hγ)
    exact ⟨z, (Order.lt_succ γ).trans_le (le_max_right _ _), hzc,
      (hstep z hzc).2.2.2 (le_max_left _ _)⟩
  have hΦ' : Φ (a ⟨n + 1, by omega⟩) (a ⟨n, by omega⟩) := by
    refine (hp _ _).2 ⟨fun i => if h : i < n + 2 then a ⟨i, h⟩ else u, ?_, ?_, ?_, h0.2.2.1⟩
    · intro i hi
      have h1 : i < n + 2 := by omega
      simp only [h1, dite_true]
      exact h0.2.1 i hi
    · simp
    · simp
  exact ⟨a ⟨n + 1, by omega⟩, ha ⟨n + 1, by omega⟩, a ⟨n, by omega⟩, ha ⟨n, by omega⟩,
    h0.1, h1c'c, hΦ'⟩

/-- Two-parameter `Σ₁`-reflection across `b <₁ d`:
given `c <₂ b <₁ d`, `z < d`, `rows 1 b z`, `Φ b z` (for `Ex rows Φ`), and `w < b`,
reflects to `b' < b`, `z' < b` with `w < b'`, `c < b'`, `rows 2 c b'`, `rows 1 b' z'`, `Φ b' z'`. -/
theorem ex_reflect_rowTwo_cov (hR : presents (· ≤ 2) false rows) {Φ : Ord → Ord → Prop}
    (hΦ : Ex rows Φ) {c b d z w : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d)
    (hz : z < d) (h1bz : rows 1 b z) (hΦbz : Φ b z) (hw : w < b) :
    ∃ b' < b, ∃ z' < b, w < b' ∧ c < b' ∧ rows 2 c b' ∧ rows 1 b' z' ∧ Φ b' z' := by
  obtain ⟨n, p, hps, hp⟩ := hΦ
  -- Quantifier block `[n + 2]` with 2 parameters:
  -- indices 0..n-1 = witnesses, index n = z', index n+1 = b',
  -- index n+2 = c (param 0), index n+3 = w (param 1).
  let mat : Matrix :=
    .neg (.conj (.neg (.le (n + 1) (n + 3)))
      (.conj (.neg (.le (n + 1) (n + 2)))
        (.conj (.row 2 (n + 2) (n + 1))
          (.conj (.row 1 (n + 1) n)
            (.conj (conjRange (fun i => .le i n) n) p)))))
  have hscope : mat.inScope ([n + 2].sum + 2) := by
    have hsum : ([n + 2] : List ℕ).sum + 2 = n + 4 := by simp
    rw [hsum]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩,
      conjRange_scope (by omega) n (fun i hi => ⟨by omega, by omega⟩),
      inScope_mono (by omega) p hps⟩
  let v : ℕ → Ord := fun i => if i = 0 then c else w
  have hv : ∀ i < 2, v i < b := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa [v] using hcb
    · simpa [v] using hw
  obtain ⟨u, hu_le, hu_n, hu_n1, hu_p⟩ := (hp b z).1 hΦbz
  have hsat_d : sigma rows (· ≤ 2) false d mat [n + 2] v := by
    simp only [sigma]
    refine ⟨fun i => u i.val, ?_, ?_⟩
    · intro i
      rcases Nat.lt_or_ge i.val n with h | h
      · exact (hu_le i.val h).trans_lt hz
      · rcases Nat.eq_or_lt_of_le h with h' | h'
        · dsimp only; rw [← h', hu_n]; exact hz
        · have heq : i.val = n + 1 := by omega
          dsimp only; rw [heq, hu_n1]; exact hbd
    · let env : ℕ → Ord := fun i =>
        if h : i < n + 2 then u i else v (i - (n + 2))
      have heu : ∀ i < n + 2, env i = u i := fun i hi => by simp [env, hi]
      have hec : env (n + 2) = c := by simp [env, v]
      have hew : env (n + 3) = w := by
        have h1 : ¬ (n + 3 < n + 2) := by omega
        have h2 : n + 3 - (n + 2) = 1 := by omega
        simp [env, h1, h2, v]
      change ¬ mat.eval rows (· ≤ 2) false env
      simp only [mat, Matrix.eval, not_not, conjRange_eval, heu n (by omega), heu (n + 1) (by omega),
        hu_n, hu_n1, hec, hew, not_le]
      refine ⟨hw, hcb, ⟨by decide, h2cb⟩, ⟨by decide, h1bz⟩,
        fun i hi => by rw [heu i (by omega)]; exact hu_le i hi,
        (eval_congr (fun i hi => (heu i hi).symm) p hps).1 hu_p⟩
  have hsat_b : sigma rows (· ≤ 2) false b mat [n + 2] v :=
    (((hR.2 1 Nat.one_pos (by decide) b d).mp h1bd).2 [n + 2] (by simp) 2 mat hscope v hv).mpr
      hsat_d
  simp only [sigma] at hsat_b
  obtain ⟨a, ha, hcond⟩ := hsat_b
  let env : ℕ → Ord := fun i =>
    if h : i < n + 2 then a ⟨i, h⟩ else v (i - (n + 2))
  have hea : ∀ i (hi : i < n + 2), env i = a ⟨i, hi⟩ := fun i hi => by simp [env, hi]
  have hec : env (n + 2) = c := by simp [env, v]
  have hew : env (n + 3) = w := by
    have h1 : ¬ (n + 3 < n + 2) := by omega
    have h2 : n + 3 - (n + 2) = 1 := by omega
    simp [env, h1, h2, v]
  change ¬ mat.eval rows (· ≤ 2) false env at hcond
  simp only [mat, Matrix.eval, not_not, conjRange_eval, hea n (by omega), hea (n + 1) (by omega),
    hec, hew, not_le] at hcond
  have hΦ' : Φ (a ⟨n + 1, by omega⟩) (a ⟨n, by omega⟩) :=
    (hp _ _).2 ⟨env, hcond.2.2.2.2.1, hea n (by omega), hea (n + 1) (by omega), hcond.2.2.2.2.2⟩
  exact ⟨a ⟨n + 1, by omega⟩, ha ⟨n + 1, by omega⟩, a ⟨n, by omega⟩, ha ⟨n, by omega⟩,
    hcond.1, hcond.2.1, hcond.2.2.1.2, hcond.2.2.2.1.2, hΦ'⟩

/-! ### 2. `D`-scaled `PatBase` source engine and `Cov` target engine -/

/-- Every `PatBase rows t k c d` implies `veblen (lvlOrd t k) 0 ∣ y` for every `y ≤ c` with
`rows 1 y c`. -/
theorem patBase_dvd_rowOne_pred (hR : presents (· ≤ 2) false rows) {t : GTm} {k : ℕ}
    {c d y : Ord} (hP : PatBase rows t k c d) (hyc : y ≤ c) (h1yc : rows 1 y c) :
    veblen (lvlOrd t k) 0 ∣ y := by
  rw [← omega0_opow_veblen_of_pos (lvlOrd_pos t k) 0]
  have h1cd : rows 1 c d := PatBase.rowOne hR hP
  have h1yd : rows 1 y d := presented_row_trans hR (by decide) h1yc h1cd
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  obtain ⟨s, z, hzd, hβs, hCs⟩ := patBase_exists_cov_at hR hP hβ
  have h1cz : rows 1 c z := rowOne_between hR (by decide) hCs.le hzd.le h1cd
  have hΦ : Ex rows (fun w z' => ∃ x', w < x' ∧ (Cov rows s x' z' ∧ rows 1 x' z')) :=
    Ex.lt.comp ((Cov.ex s).guard (by decide)) (fun _ _ h => h.1.le)
  obtain ⟨z', hz', x', hux', hCx', h1x'⟩ :=
    hΦ.reflect hR h1yd hu ⟨z, hzd, c, hu.trans_le hyc, hCs, h1cz⟩
  exact ⟨x', hux', hCx'.le.trans_lt hz',
    (opow_dvd_opow ω hβs).trans (rank hR (RnGammaZero.val s) s rfl x' z' h1x' hCx')⟩

/-- **`Π₂`-lifted target gap for `PatBase rows t k c d`**:
for any `b'` with `rows 2 c b'` and any `y < b'`, `y + veblen (lvlOrd t k) 0 ≤ b'`. -/
theorem patBase_target_add_le (hR : presents (· ≤ 2) false rows) {t : GTm} {k : ℕ}
    {c d b' : Ord} (hP : PatBase rows t k c d) (h2cb' : rows 2 c b') :
    ∀ y < b', y + veblen (lvlOrd t k) 0 ≤ b' := by
  rw [← omega0_opow_veblen_of_pos (lvlOrd_pos t k) 0]
  have h1cd : rows 1 c d := PatBase.rowOne hR hP
  refine add_opow_le_of_cofinal (isSuccLimit_veblen_of_pos (lvlOrd_pos t k) 0) fun β hβ => ?_
  obtain ⟨s, z, hzd, hβs, hCs⟩ := patBase_exists_cov_at hR hP hβ
  have h1cz : rows 1 c z := rowOne_between hR (by decide) hCs.le hzd.le h1cd
  have hΦ : Ex rows (fun w z' => ∃ x', w < x' ∧ (Cov rows s x' z' ∧ rows 1 x' z')) :=
    Ex.lt.comp ((Cov.ex s).guard (by decide)) (fun _ _ h => h.1.le)
  have hc_cof : ∀ u < c, ∃ z' < c, ∃ x', u < x' ∧ (Cov rows s x' z' ∧ rows 1 x' z') := fun u hu =>
    hΦ.reflect hR h1cd hu ⟨z, hzd, c, hu, hCs, h1cz⟩
  have hb'_cof := hΦ.lift hR h2cb' hc_cof
  intro u hu
  obtain ⟨z', hz', x', hux', hCx', h1x'⟩ := hb'_cof u hu
  exact ⟨x', hCx'.le.trans_lt hz', hux',
    (opow_dvd_opow ω hβs).trans (rank hR (RnGammaZero.val s) s rfl x' z' h1x' hCx')⟩

/-- **`D`-scaled `PatBase` source engine (Theorem A).**
If `0 < D`, `PatBase rows t k c d`, and `D` divides every positive `<₁`-predecessor of `c`,
then `u + D * ω ^ (lvlOrd t k) ≤ c` for every `u < c`. -/
theorem patBase_add_mul_opow_le (hR : presents (· ≤ 2) false rows) {D : Ord} (hD : 0 < D) :
    ∀ v : Ord, ∀ (t : GTm) (k : ℕ), lvlOrd t k = v →
      ∀ {c d : Ord}, PatBase rows t k c d →
        (∀ y, 0 < y → y ≤ c → rows 1 y c → D ∣ y) →
        ∀ u < c, u + D * (ω : Ord) ^ v ≤ c := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v IH =>
    intro t k htk c d hP hdvd u hu
    cases k with
    | zero =>
      cases t with
      | nil =>
        have hv1 : v = (1 : Ord) := by simpa [lvlOrd, RnGammaZero.val] using htk.symm
        subst hv1
        simpa [Nat.cast_one] using forkPos_add_mul_opow_le hR (n := 0) hP hdvd u hu
      | zeroNode b₁ r₁ =>
        set t₀ : GTm := .zeroNode b₁ r₁
        have ht₀ : t₀ ≠ .nil := by simp [t₀]
        obtain ⟨γ, ⟨hcγ, h2cγ⟩, hCt, h1γd⟩ := hP
        have htpos : (0 : Ord) < RnGammaZero.val t₀ := val_pos_of_ne_nil ht₀
        have hv_eq : v = ω * RnGammaZero.val t₀ := by
          rw [← htk]; simp only [lvlOrd, Nat.cast_zero, add_zero]
          exact one_add_omega0_mul_of_pos htpos
        have hlimv : Order.IsSuccLimit v := by
          rw [hv_eq]; exact Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 htpos
        have hγd : γ < d := Cov.lt_of_ne_nil ht₀ hCt
        refine le_of_forall_lt fun η hη => ?_
        rcases lt_add_cases hη with h | ⟨δ, hδ, rfl⟩
        · exact h.trans hu
        · have hnorm : Order.IsNormal (fun ξ : Ord => D * (ω : Ord) ^ ξ) :=
            (Ordinal.isNormal_mul_right hD).comp (Ordinal.isNormal_opow one_lt_omega0)
          have hex : ∃ ξ < v, δ < D * (ω : Ord) ^ ξ := by
            by_contra hall
            push Not at hall
            exact (not_le.2 hδ) ((Order.isNormal_iff.1 hnorm).2 v hlimv δ hall)
          obtain ⟨ξ, hξv, hδξ⟩ := hex
          rw [hv_eq] at hξv
          obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξv
          obtain ⟨t', d', hα't', ht't, hd'd, hCt'⟩ := dom hR t₀ γ d hCt α' hα'
          obtain ⟨b, hbγ, hPb⟩ := patBase_below_of_cov hR hcγ hγd h2cγ h1γd hd'd hCt' (m + 1)
          have hξ_lt : ω * α' + (m : Ord) < lvlOrd t' (m + 1) := by
            have h1 : ω * α' ≤ (1 : Ord) + ω * RnGammaZero.val t' :=
              (mul_le_mul_right hα't' ω).trans le_add_self
            have h2 : (m : Ord) < ((m + 1 : ℕ) : Ord) := by exact_mod_cast Nat.lt_succ_self m
            exact (add_le_add_left h1 (m : Ord)).trans_lt ((add_lt_add_iff_left _).2 h2)
          have hl_lt : lvlOrd t' (m + 1) < v := by
            rw [hv_eq]; exact level_lt_omega0_mul ht't m
          obtain ⟨c', hc'c, _, _, huc', h1c'c, hP'⟩ :=
            ex_reflect_rowOne_pred hR (PatBase.ex t' (m + 1)) hcγ h2cγ hbγ hPb hu
          have hdvd' : ∀ y, 0 < y → y ≤ c' → rows 1 y c' → D ∣ y := fun y hypos hyc' h1yc' =>
            hdvd y hypos (hyc'.trans hc'c.le) (presented_row_trans hR (by decide) h1yc' h1c'c)
          have hstep := IH (lvlOrd t' (m + 1)) hl_lt t' (m + 1) rfl hP' hdvd' u huc'
          have hδ_le : δ < D * (ω : Ord) ^ lvlOrd t' (m + 1) :=
            hδξ.trans (hnorm.strictMono hξ_lt)
          exact ((add_lt_add_iff_left u).2 hδ_le).trans_le (hstep.trans hc'c.le)
      | baseNode t₁ k₁ b₁ r₁ =>
        set t₀ : GTm := .baseNode t₁ k₁ b₁ r₁
        have ht₀ : t₀ ≠ .nil := by simp [t₀]
        obtain ⟨γ, ⟨hcγ, h2cγ⟩, hCt, h1γd⟩ := hP
        have htpos : (0 : Ord) < RnGammaZero.val t₀ := val_pos_of_ne_nil ht₀
        have hv_eq : v = ω * RnGammaZero.val t₀ := by
          rw [← htk]; simp only [lvlOrd, Nat.cast_zero, add_zero]
          exact one_add_omega0_mul_of_pos htpos
        have hlimv : Order.IsSuccLimit v := by
          rw [hv_eq]; exact Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 htpos
        have hγd : γ < d := Cov.lt_of_ne_nil ht₀ hCt
        refine le_of_forall_lt fun η hη => ?_
        rcases lt_add_cases hη with h | ⟨δ, hδ, rfl⟩
        · exact h.trans hu
        · have hnorm : Order.IsNormal (fun ξ : Ord => D * (ω : Ord) ^ ξ) :=
            (Ordinal.isNormal_mul_right hD).comp (Ordinal.isNormal_opow one_lt_omega0)
          have hex : ∃ ξ < v, δ < D * (ω : Ord) ^ ξ := by
            by_contra hall
            push Not at hall
            exact (not_le.2 hδ) ((Order.isNormal_iff.1 hnorm).2 v hlimv δ hall)
          obtain ⟨ξ, hξv, hδξ⟩ := hex
          rw [hv_eq] at hξv
          obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξv
          obtain ⟨t', d', hα't', ht't, hd'd, hCt'⟩ := dom hR t₀ γ d hCt α' hα'
          obtain ⟨b, hbγ, hPb⟩ := patBase_below_of_cov hR hcγ hγd h2cγ h1γd hd'd hCt' (m + 1)
          have hξ_lt : ω * α' + (m : Ord) < lvlOrd t' (m + 1) := by
            have h1 : ω * α' ≤ (1 : Ord) + ω * RnGammaZero.val t' :=
              (mul_le_mul_right hα't' ω).trans le_add_self
            have h2 : (m : Ord) < ((m + 1 : ℕ) : Ord) := by exact_mod_cast Nat.lt_succ_self m
            exact (add_le_add_left h1 (m : Ord)).trans_lt ((add_lt_add_iff_left _).2 h2)
          have hl_lt : lvlOrd t' (m + 1) < v := by
            rw [hv_eq]; exact level_lt_omega0_mul ht't m
          obtain ⟨c', hc'c, _, _, huc', h1c'c, hP'⟩ :=
            ex_reflect_rowOne_pred hR (PatBase.ex t' (m + 1)) hcγ h2cγ hbγ hPb hu
          have hdvd' : ∀ y, 0 < y → y ≤ c' → rows 1 y c' → D ∣ y := fun y hypos hyc' h1yc' =>
            hdvd y hypos (hyc'.trans hc'c.le) (presented_row_trans hR (by decide) h1yc' h1c'c)
          have hstep := IH (lvlOrd t' (m + 1)) hl_lt t' (m + 1) rfl hP' hdvd' u huc'
          have hδ_le : δ < D * (ω : Ord) ^ lvlOrd t' (m + 1) :=
            hδξ.trans (hnorm.strictMono hξ_lt)
          exact ((add_lt_add_iff_left u).2 hδ_le).trans_le (hstep.trans hc'c.le)
    | succ k' =>
      obtain ⟨⟨b₀, hb₀, hb₀d⟩, h2cd⟩ := hP
      have hcd : c < d := (PatBase.lt hb₀).trans hb₀d
      have hv_eq : v = lvlOrd t k' + 1 := by
        rw [← htk]; simp [lvlOrd, Nat.cast_succ, add_assoc]
      have hlt : lvlOrd t k' < v := by rw [hv_eq]; exact lt_add_one _
      have hmul : u + (D * (ω : Ord) ^ lvlOrd t k') * ω ≤ c :=
        add_mul_omega0_le_of_step (P := fun _ => True) hu trivial (fun w hwc _ => by
          obtain ⟨c', hc'c, _, _, hwc', h1c'c, hP'⟩ :=
            ex_reflect_rowOne_pred hR (PatBase.ex t k') hcd h2cd hb₀d hb₀ hwc
          have hdvd' : ∀ y, 0 < y → y ≤ c' → rows 1 y c' → D ∣ y := fun y hypos hyc' h1yc' =>
            hdvd y hypos (hyc'.trans hc'c.le) (presented_row_trans hR (by decide) h1yc' h1c'c)
          exact ⟨c', hc'c, trivial, IH (lvlOrd t k') hlt t k' rfl hP' hdvd' w hwc'⟩)
      rw [hv_eq, opow_add_one, ← mul_assoc]
      exact hmul

/-- Corollary: `D * ω ^ (lvlOrd t k) ∣ c`. -/
theorem patBase_mul_opow_dvd (hR : presents (· ≤ 2) false rows) {D : Ord} (hD : 0 < D)
    {t : GTm} {k : ℕ} {c d : Ord} (hP : PatBase rows t k c d)
    (hdvd : ∀ y, 0 < y → y ≤ c → rows 1 y c → D ∣ y) :
    D * (ω : Ord) ^ lvlOrd t k ∣ c :=
  dvd_of_forall_add_le
    (bot_lt_iff_ne_bot.2 (mul_ne_zero hD.ne' (opow_pos _ omega0_pos).ne'))
    (patBase_add_mul_opow_le hR hD (lvlOrd t k) t k rfl hP hdvd)

/-- Corollary: `D * ω ^ (lvlOrd t k) ≤ c`. -/
theorem patBase_mul_opow_le (hR : presents (· ≤ 2) false rows) {D : Ord} (hD : 0 < D)
    {t : GTm} {k : ℕ} {c d : Ord} (hP : PatBase rows t k c d)
    (hdvd : ∀ y, 0 < y → y ≤ c → rows 1 y c → D ∣ y) :
    D * (ω : Ord) ^ lvlOrd t k ≤ c :=
  Ordinal.le_of_dvd (PatBase.source_pos hR hP).ne' (patBase_mul_opow_dvd hR hD hP hdvd)

/-- **`D`-scaled `Cov` target engine (Theorem B).**
If `0 < D`, every `b'` with `rows 2 c b'` satisfies `∀ y < b', y + D ≤ b'`, and
`c <₂ b`, `rows 1 b d`, `Cov rows t b d`, then `y + D * ω ^ (val t) ≤ b` for every `y < b`. -/
theorem cov_target_add_mul_opow_le (hR : presents (· ≤ 2) false rows) {D c : Ord} (hD : 0 < D)
    (hgap : ∀ b', rows 2 c b' → ∀ y < b', y + D ≤ b') :
    ∀ v : Ord, ∀ (t : GTm), RnGammaZero.val t = v →
      ∀ {b d : Ord}, c < b → rows 2 c b → rows 1 b d → Cov rows t b d →
        ∀ y < b, y + D * (ω : Ord) ^ v ≤ b := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v IH =>
    intro t ht b d hcb h2cb h1bd hCt y hy
    rcases eq_or_ne v 0 with rfl | hv0
    · simpa [opow_zero, mul_one] using hgap b h2cb y hy
    · have ht_ne : t ≠ .nil := by
        intro hnil; subst hnil; exact hv0 ht.symm
      have hbd : b < d := Cov.lt_of_ne_nil ht_ne hCt
      by_cases hlimv : Order.IsSuccLimit v
      · -- Limit case: `Order.IsSuccLimit v`
        refine le_of_forall_lt fun η hη => ?_
        rcases lt_add_cases hη with h | ⟨δ, hδ, rfl⟩
        · exact h.trans hy
        · have hnorm : Order.IsNormal (fun ξ : Ord => D * (ω : Ord) ^ ξ) :=
            (Ordinal.isNormal_mul_right hD).comp (Ordinal.isNormal_opow one_lt_omega0)
          have hex : ∃ β < v, δ < D * (ω : Ord) ^ β := by
            by_contra hall
            push Not at hall
            exact (not_le.2 hδ) ((Order.isNormal_iff.1 hnorm).2 v hlimv δ hall)
          obtain ⟨β, hβv, hδβ⟩ := hex
          obtain ⟨s, z, hβs, hsv, hzd, hCs⟩ := dom hR t b d hCt β (ht.symm ▸ hβv)
          have h1bz : rows 1 b z := rowOne_between hR (by decide) hCs.le hzd.le h1bd
          obtain ⟨b', hb'b, z', _, hyb', hcb', h2cb', h1b'z', hCs'⟩ :=
            ex_reflect_rowTwo_cov hR (Cov.ex s) hcb hbd h2cb h1bd hzd h1bz hCs hy
          have hIH := IH (RnGammaZero.val s) (ht ▸ hsv) s rfl hcb' h2cb' h1b'z' hCs' y hyb'
          have hδ_le : δ < D * (ω : Ord) ^ RnGammaZero.val s :=
            hδβ.trans_le (mul_le_mul_right (opow_le_opow_right omega0_pos hβs) D)
          exact ((add_lt_add_iff_left y).2 hδ_le).trans_le (hIH.trans hb'b.le)
      · -- Successor case: `v = Order.succ β = β + 1`
        have hnotpre : ¬ Order.IsSuccPrelimit v := by
          intro hpre
          exact hlimv ⟨by rw [isMin_iff_eq_bot]; exact hv0, hpre⟩
        rw [Order.isSuccPrelimit_iff_succ_lt] at hnotpre
        push Not at hnotpre
        obtain ⟨β, hβv, hvβ⟩ := hnotpre
        have hveq : v = Order.succ β := le_antisymm hvβ (Order.succ_le_of_lt hβv)
        subst hveq
        have hβlt : β < RnGammaZero.val t := by rw [ht]; exact Order.lt_succ β
        have hstep : y + (D * (ω : Ord) ^ β) * ω ≤ b :=
          add_mul_omega0_le_of_step (P := fun _ => True) hy trivial (fun w hwb _ => by
            obtain ⟨s, z, hβs, hsv, hzd, hCs⟩ := dom hR t b d hCt β hβlt
            have h1bz : rows 1 b z := rowOne_between hR (by decide) hCs.le hzd.le h1bd
            obtain ⟨b', hb'b, z', _, hwb', hcb', h2cb', h1b'z', hCs'⟩ :=
              ex_reflect_rowTwo_cov hR (Cov.ex s) hcb hbd h2cb h1bd hzd h1bz hCs hwb
            have hs_lt : RnGammaZero.val s < Order.succ β := ht ▸ hsv
            have hIH := IH (RnGammaZero.val s) hs_lt s rfl hcb' h2cb' h1b'z' hCs' w hwb'
            have hmono : w + D * (ω : Ord) ^ β ≤ w + D * (ω : Ord) ^ RnGammaZero.val s :=
              add_le_add_right (mul_le_mul_right (opow_le_opow_right omega0_pos hβs) D) w
            exact ⟨b', hb'b, trivial, hmono.trans hIH⟩)
        rw [Order.succ_eq_add_one, opow_add_one, ← mul_assoc]
        exact hstep

/-! ### 3. Exact Wilken 2021 §3.1 `E₄` (`0 <₂ 1 <₁ 2 <₂ 3`) and `AltChain` landmarks -/

theorem val_gammaTerm_one : RnGammaZero.val (gammaTerm 1) = veblen 1 0 := by
  simp [gammaTerm, RnGammaZero.val]

theorem lvlOrd_gammaTerm_one : lvlOrd (gammaTerm 1) 0 = veblen 1 0 := by
  have hpos : (0 : Ord) < veblen 1 0 := veblen_pos (o := 1) (a := 0)
  have h1 : lvlOrd (gammaTerm 1) 0 = ω * veblen 1 0 := by
    simp only [lvlOrd, val_gammaTerm_one, Nat.cast_zero, add_zero]
    exact one_add_omega0_mul_of_pos hpos
  rw [h1]
  have heps : (ω : Ord) ^ veblen 1 0 = veblen 1 0 := omega0_opow_veblen_of_pos zero_lt_one 0
  have hle : (ω : Ord) ≤ veblen 1 0 := by
    calc (ω : Ord) = (ω : Ord) ^ (1 : Ord) := (opow_one ω).symm
      _ ≤ (ω : Ord) ^ veblen 1 0 :=
        opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 hpos)
      _ = veblen 1 0 := heps
  have hadd : (1 : Ord) + veblen 1 0 = veblen 1 0 :=
    Ordinal.one_add_of_omega0_le hle
  calc (ω : Ord) * veblen 1 0
      = (ω : Ord) ^ (1 : Ord) * (ω : Ord) ^ veblen 1 0 := by rw [opow_one, heps]
    _ = (ω : Ord) ^ ((1 : Ord) + veblen 1 0) := (opow_add ω 1 _).symm
    _ = (ω : Ord) ^ veblen 1 0 := by rw [hadd]
    _ = veblen 1 0 := heps

/-- General `(n + 1)`-link alternating chain source lower bound:
`veblen (lvlOrd (gammaTerm n) 0) 0 * ω ^ (lvlOrd (gammaTerm n) 0) ≤ x₀` (and divides `x₀`). -/
theorem altChain_source_dvd (hR : presents (· ≤ 2) false rows) {n : ℕ} {x₀ xtop : Ord}
    (hchain : AltChain rows n x₀ xtop) :
    veblen (lvlOrd (gammaTerm n) 0) 0 * (ω : Ord) ^ lvlOrd (gammaTerm n) 0 ∣ x₀ := by
  have hP := (altChain_patBase hR hchain).1
  exact patBase_mul_opow_dvd hR (veblen_pos (o := lvlOrd (gammaTerm n) 0) (a := 0)) hP
    (fun y _ hy h1 => patBase_dvd_rowOne_pred hR hP hy h1)

theorem altChain_source_le (hR : presents (· ≤ 2) false rows) {n : ℕ} {x₀ xtop : Ord}
    (hchain : AltChain rows n x₀ xtop) :
    veblen (lvlOrd (gammaTerm n) 0) 0 * (ω : Ord) ^ lvlOrd (gammaTerm n) 0 ≤ x₀ :=
  Ordinal.le_of_dvd (PatBase.source_pos hR (altChain_patBase hR hchain).1).ne'
    (altChain_source_dvd hR hchain)

/-- **Wilken 2021 §3.1 line 1226–1228 (`E₄`: `x₀ <₂ x₁ <₁ x₂ <₂ x₃`), point `x₀`**:
`φ(ε₀, 0) · ε₀ ∣ x₀` and `φ(ε₀, 0) · ε₀ ≤ x₀`. -/
theorem e4_source_dvd (hR : presents (· ≤ 2) false rows) {x₀ x₁ x₂ x₃ : Ord}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (h2_01 : rows 2 x₀ x₁) (h1_12 : rows 1 x₁ x₂) (h2_23 : rows 2 x₂ x₃) :
    veblen (veblen 1 0) 0 * veblen 1 0 ∣ x₀ := by
  have hchain : AltChain rows 1 x₀ x₃ :=
    ⟨x₁, ⟨h01, h2_01⟩, x₂, ⟨h12, h1_12⟩, ⟨h23, h2_23⟩⟩
  have hdvd := altChain_source_dvd hR hchain
  rwa [lvlOrd_gammaTerm_one, omega0_opow_veblen_of_pos zero_lt_one 0] at hdvd

theorem e4_source_le (hR : presents (· ≤ 2) false rows) {x₀ x₁ x₂ x₃ : Ord}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (h2_01 : rows 2 x₀ x₁) (h1_12 : rows 1 x₁ x₂) (h2_23 : rows 2 x₂ x₃) :
    veblen (veblen 1 0) 0 * veblen 1 0 ≤ x₀ :=
  Ordinal.le_of_dvd
    (Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) h01 h2_01).pos.ne'
    (e4_source_dvd hR h01 h12 h23 h2_01 h1_12 h2_23)

/-- **Wilken 2021 §3.1 line 1228 (`E₄`), point `x₁`**:
`φ(ε₀, 0) · ε₀ · 2 ≤ x₁` (`β + β ≤ γ`). -/
theorem e4_mid1_le (hR : presents (· ≤ 2) false rows) {x₀ x₁ x₂ x₃ : Ord}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (h2_01 : rows 2 x₀ x₁) (h1_12 : rows 1 x₁ x₂) (h2_23 : rows 2 x₂ x₃) :
    veblen (veblen 1 0) 0 * veblen 1 0 * 2 ≤ x₁ := by
  have hchain : AltChain rows 1 x₀ x₃ :=
    ⟨x₁, ⟨h01, h2_01⟩, x₂, ⟨h12, h1_12⟩, ⟨h23, h2_23⟩⟩
  have hP := (altChain_patBase hR hchain).1
  have hgap : ∀ b', rows 2 x₀ b' → ∀ y < b', y + veblen (veblen 1 0) 0 ≤ b' := by
    intro b' h2 y hy
    have h := patBase_target_add_le hR hP h2 y hy
    rwa [lvlOrd_gammaTerm_one] at h
  have h1_23 : rows 1 x₂ x₃ := rowOne_of_rowTwo hR h2_23
  have h1_13 : rows 1 x₁ x₃ := presented_row_trans hR (by decide) h1_12 h1_23
  have hCov : Cov rows (gammaTerm 1) x₁ x₃ :=
    ⟨x₃, ⟨x₂, h12, ⟨x₃, ⟨h23, h2_23⟩, le_rfl⟩, h1_23⟩, le_rfl⟩
  have hstep := cov_target_add_mul_opow_le hR (veblen_pos (o := veblen 1 0) (a := 0)) hgap
    (veblen 1 0) (gammaTerm 1) val_gammaTerm_one h01 h2_01 h1_13 hCov x₀ h01
  rw [omega0_opow_veblen_of_pos zero_lt_one 0] at hstep
  have hx0 := e4_source_le hR h01 h12 h23 h2_01 h1_12 h2_23
  set β : Ord := veblen (veblen 1 0) 0 * veblen 1 0
  calc β * 2 = β * (1 + 1) := by norm_num
    _ = β + β := by rw [mul_add, mul_one]
    _ ≤ x₀ + β := add_le_add hx0 le_rfl
    _ ≤ x₁ := hstep

/-- **Wilken 2021 §3.1 line 1228 (`E₄`), point `x₂`**:
`φ(ε₀, 0) · ε₀ · 2 + ε₀ · ω ≤ x₂` (`γ + ε₀ · ω ≤ δ`). -/
theorem e4_mid2_le (hR : presents (· ≤ 2) false rows) {x₀ x₁ x₂ x₃ : Ord}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (h2_01 : rows 2 x₀ x₁) (h1_12 : rows 1 x₁ x₂) (h2_23 : rows 2 x₂ x₃) :
    veblen (veblen 1 0) 0 * veblen 1 0 * 2 + veblen 1 0 * ω ≤ x₂ := by
  have hx1 := e4_mid1_le hR h01 h12 h23 h2_01 h1_12 h2_23
  have hfork : ForkPos rows 0 x₂ x₃ := ⟨h23, h2_23⟩
  have hstep := forkPos_add_mul_opow_le hR hfork
    (fun y _ hy h1 => by
      simpa using fork_dvd_rowOne_pred hR hfork hy h1) x₁ h12
  simp only [zero_add, Nat.cast_one, opow_one] at hstep
  exact (add_le_add hx1 le_rfl).trans hstep

/-- **Wilken 2021 §3.1 line 1228 (`E₄`), point `x₃`**:
`φ(ε₀, 0) · ε₀ · 2 + ε₀ · (ω + 1) ≤ x₃` (`δ + ε₀ ≤ x₃`). -/
theorem e4_top_le (hR : presents (· ≤ 2) false rows) {x₀ x₁ x₂ x₃ : Ord}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (h2_01 : rows 2 x₀ x₁) (h1_12 : rows 1 x₁ x₂) (h2_23 : rows 2 x₂ x₃) :
    veblen (veblen 1 0) 0 * veblen 1 0 * 2 + veblen 1 0 * (ω + 1) ≤ x₃ := by
  have hx2 := e4_mid2_le hR h01 h12 h23 h2_01 h1_12 h2_23
  have hfork : ForkPos rows 0 x₂ x₃ := ⟨h23, h2_23⟩
  have hgap : x₂ + veblen 1 0 ≤ x₃ := by
    simpa using fork_target_add_le hR hfork h2_23 x₂ h23
  calc veblen (veblen 1 0) 0 * veblen 1 0 * 2 + veblen 1 0 * (ω + 1)
      = veblen (veblen 1 0) 0 * veblen 1 0 * 2 + (veblen 1 0 * ω + veblen 1 0) := by
        rw [mul_add, mul_one]
    _ = (veblen (veblen 1 0) 0 * veblen 1 0 * 2 + veblen 1 0 * ω) + veblen 1 0 := by
        rw [add_assoc]
    _ ≤ x₂ + veblen 1 0 := add_le_add hx2 le_rfl
    _ ≤ x₃ := hgap

/-- Valid 4-point order-2 code `E₄`: `0 ≤₁ 1 ≤₁ 2 ≤₁ 3`, `0 ≤₂ 1`, `2 ≤₂ 3`
(Wilken 2021 §3.1 line 1226–1228). -/
@[irreducible] def e4Code : ℕ :=
  encodeMatrix 2 4 (fun r i j =>
    match r with
    | 1 => decide (i ≤ j)
    | _ => decide (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)))

theorem e4Code_size : size e4Code = 4 := by
  unfold e4Code; exact size_encodeMatrix _ _ _

theorem e4Code_first {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    rel e4Code 1 i j ↔ i ≤ j := by
  unfold e4Code
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem e4Code_second {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    rel e4Code 2 i j ↔ (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)) := by
  unfold e4Code
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

/-- `e4Code` is a valid order-2 pattern (`pattern 2 e4Code`). -/
theorem e4Code_pattern : pattern 2 e4Code := by
  refine ⟨by rw [e4Code_size]; decide, ?_⟩
  intro r hr x hx y hy z hz
  rw [e4Code_size] at hx hy hz
  have hz0 (a b : ℕ) : rel e4Code 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, e4Code_first hx hx, e4Code_first hx hy,
      e4Code_first hy hz, e4Code_first hx hz, hz0]
    omega
  · simp only [show 1 + 1 = 2 from rfl, e4Code_second hx hx,
      e4Code_second hx hy, e4Code_second hy hz, e4Code_second hx hz,
      e4Code_first hx hy, e4Code_first hy hz]
    interval_cases x <;> interval_cases y <;> interval_cases z <;> simp

/-- The canonical unmarked value `V(E₄)` of the four-point `E₄`-pattern. -/
noncomputable def e4Value : Ord := canonicalValue 2 e4Code

theorem e4Value_mem : e4Value ∈ canonicalRange 2 :=
  ⟨e4Code, e4Code_pattern, rfl⟩

noncomputable def e4Canon : canonicalRange 2 := ⟨e4Value, e4Value_mem⟩

theorem e4Value_spec (hR : presents (· ≤ 2) false rows) :
    valueIs rows 2 e4Code e4Value := by
  rw [e4Value, ← codeValue_eq_canonical hR e4Code_pattern]
  exact codeValue_valueIs hR e4Code_pattern

theorem exists_e4_of_e4Value (hR : presents (· ≤ 2) false rows) :
    ∃ x₀ x₁ x₂ x₃ : Ord, x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ ≤ e4Value ∧
      rows 2 x₀ x₁ ∧ rows 1 x₁ x₂ ∧ rows 2 x₂ x₃ := by
  obtain ⟨⟨f, ⟨hf_mono, hf_rel⟩, _, hf_max⟩, -⟩ := e4Value_spec hR
  let i0 : Fin (size e4Code) := ⟨0, by rw [e4Code_size]; decide⟩
  let i1 : Fin (size e4Code) := ⟨1, by rw [e4Code_size]; decide⟩
  let i2 : Fin (size e4Code) := ⟨2, by rw [e4Code_size]; decide⟩
  let i3 : Fin (size e4Code) := ⟨3, by rw [e4Code_size]; decide⟩
  have h01 : f i0 < f i1 := hf_mono (show i0 < i1 by decide)
  have h12 : f i1 < f i2 := hf_mono (show i1 < i2 by decide)
  have h23 : f i2 < f i3 := hf_mono (show i2 < i3 by decide)
  have h2_01 : rows 2 (f i0) (f i1) :=
    hf_rel 2 (by decide) i0 i1 ((e4Code_second (by decide) (by decide)).2 (by decide))
  have h1_12 : rows 1 (f i1) (f i2) :=
    hf_rel 1 (by decide) i1 i2 ((e4Code_first (by decide) (by decide)).2 (by decide))
  have h2_23 : rows 2 (f i2) (f i3) :=
    hf_rel 2 (by decide) i2 i3 ((e4Code_second (by decide) (by decide)).2 (by decide))
  exact ⟨f i0, f i1, f i2, f i3, h01, h12, h23, hf_max ⟨i3, rfl⟩, h2_01, h1_12, h2_23⟩

/-- **`φ(ε₀, 0) ≤ ι(V(E₄))` unconditionally** (Wilken 2021 §3.1 line 1226). -/
theorem veblen_eps0_zero_le_valueIndex_e4 :
    veblen (veblen 1 0) 0 ≤ valueIndex e4Canon := by
  have hR := RnWilken313.presents_rows
  obtain ⟨x₀, x₁, x₂, x₃, h01, h12, h23, hx3, h2_01, h1_12, h2_23⟩ :=
    exists_e4_of_e4Value hR
  have hchain : AltChain RnWilken313.rows 1 x₀ x₃ :=
    ⟨x₁, ⟨h01, h2_01⟩, x₂, ⟨h12, h1_12⟩, ⟨h23, h2_23⟩⟩
  have hP := (altChain_patBase hR hchain).1
  have hx0_lt_val : x₀ < e4Value := (h01.trans (h12.trans h23)).trans_le hx3
  have hx0_cb : x₀ < coreBound := hx0_lt_val.trans (canonical_lt_coreBound e4Canon)
  have hle := veblen_le_idxBelow_patBase hR hx0_cb hP
  rw [lvlOrd_gammaTerm_one] at hle
  exact hle.trans ((idxBelow_mono hx0_lt_val.le).trans_eq (idxBelow_eq_valueIndex e4Canon))

/-- **`φ(ε₀, 0) · ε₀ · 2 + ε₀ · (ω + 1) ≤ V(E₄)` unconditionally**
(Wilken 2021 §3.1 line 1226–1228). -/
theorem e4_exact_wilken_lower_bound :
    veblen (veblen 1 0) 0 * veblen 1 0 * 2 + veblen 1 0 * (ω + 1) ≤ e4Value := by
  have hR := RnWilken313.presents_rows
  obtain ⟨x₀, x₁, x₂, x₃, h01, h12, h23, hx3, h2_01, h1_12, h2_23⟩ :=
    exists_e4_of_e4Value hR
  exact (e4_top_le hR h01 h12 h23 h2_01 h1_12 h2_23).trans hx3

/-! ### 4. Exact Wilken 2021 §3.1 `G₀` (`c <₂ b <₁ d ∧ c <₂ d`) landmarks -/

/-- In any `G₀`-configuration (`c <₂ b <₁ d ∧ c <₂ d`), EVERY `<₂`-pair `α <₂ β` on the main line
below `c` (`rows 1 β c`) initiates an `(n + 1)`-link alternating chain `AltChain rows n α γ`
below `c` for every `n : ℕ`. -/
theorem g0_exists_altChain_from (hR : presents (· ≤ 2) false rows) {c b d α β : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d)
    (hαβ : α < β) (hβc : β < c) (h2αβ : rows 2 α β) (h1βc : rows 1 β c) :
    ∀ n : ℕ, ∃ γ < c, AltChain rows n α γ ∧ rows 1 γ c
  | 0 => ⟨β, hβc, ⟨hαβ, h2αβ⟩, h1βc⟩
  | n + 1 => by
    obtain ⟨α', γ, hβα', hγc, hchain, h1γc⟩ :=
      g0_exists_altChain hR hcb hbd h2cb h1bd h2cd n β hβc
    have h1βα' : rows 1 β α' :=
      rowOne_between hR (by decide) hβα'.le ((AltChain.lt hchain).trans hγc).le h1βc
    exact ⟨γ, hγc, ⟨β, ⟨hαβ, h2αβ⟩, α', ⟨hβα', h1βα'⟩, hchain⟩, h1γc⟩

/-- **Wilken 2021 §3.1 line 1234 (`α₁ = ν_{Γ₀}^{Γ₀} = Γ₀²`)**:
In any `G₀`-configuration, every `<₂`-pair `α <₂ β` on the main line below `c` (`rows 1 β c`)
satisfies `∀ u < α, u + Γ₀ ^ 2 ≤ α`, hence `Γ₀ ^ 2 ∣ α` and `Γ₀ ^ 2 ≤ α`. -/
theorem g0_gamma0_sq_add_le_mainLine (hR : presents (· ≤ 2) false rows) {c b d α β : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d)
    (hαβ : α < β) (hβc : β < c) (h2αβ : rows 2 α β) (h1βc : rows 1 β c) :
    ∀ u < α, u + (Γ₀ : Ord) ^ (2 : Ord) ≤ α := by
  have h1αc : rows 1 α c := presented_row_trans hR (by decide) (rowOne_of_rowTwo hR h2αβ) h1βc
  have hαc : α < c := hαβ.trans hβc
  have hdvdα : ∀ y, 0 < y → y ≤ α → rows 1 y α → (Γ₀ : Ord) ∣ y := fun y _ hyα h1yα =>
    g0_dvd_rowOne_pred hR hcb hbd h2cb h1bd h2cd (hyα.trans hαc.le)
      (presented_row_trans hR (by decide) h1yα h1αc)
  have hGpos : (0 : Ord) < Γ₀ := isSuccLimit_gamma0.bot_lt
  have hsq : (Γ₀ : Ord) ^ (2 : Ord) = (Γ₀ : Ord) * (ω : Ord) ^ (Γ₀ : Ord) := by
    rw [omega0_opow_gamma0, show (2 : Ord) = 1 + 1 by norm_num, opow_add, opow_one]
  rw [hsq]
  intro u hu
  refine le_of_forall_lt fun η hη => ?_
  rcases lt_add_cases hη with h | ⟨δ, hδ, rfl⟩
  · exact h.trans hu
  · have hnorm : Order.IsNormal (fun ξ : Ord => (Γ₀ : Ord) * (ω : Ord) ^ ξ) :=
      (Ordinal.isNormal_mul_right hGpos).comp (Ordinal.isNormal_opow one_lt_omega0)
    have hex : ∃ ξ < (Γ₀ : Ord), δ < (Γ₀ : Ord) * (ω : Ord) ^ ξ := by
      by_contra hall
      push Not at hall
      exact (not_le.2 hδ) ((Order.isNormal_iff.1 hnorm).2 Γ₀ isSuccLimit_gamma0 δ hall)
    obtain ⟨ξ, hξG, hδξ⟩ := hex
    rw [RnGammaZero.gamma0_eq_nfp] at hξG
    obtain ⟨n, hn⟩ := lt_nfp_iff.1 hξG
    obtain ⟨γ, _, hchain, _⟩ :=
      g0_exists_altChain_from hR hcb hbd h2cb h1bd h2cd hαβ hβc h2αβ h1βc n
    have hP := (altChain_patBase hR hchain).1
    have hstep := patBase_add_mul_opow_le hR hGpos (lvlOrd (gammaTerm n) 0)
      (gammaTerm n) 0 rfl hP hdvdα u hu
    have hξ_le : ξ ≤ lvlOrd (gammaTerm n) 0 := by
      have h1 : ξ < RnGammaZero.val (gammaTerm n) :=
        LT.lt.trans_le hn (iter_veblen_le_val_gammaTerm n)
      have h2 : RnGammaZero.val (gammaTerm n) ≤ lvlOrd (gammaTerm n) 0 := by
        simp only [lvlOrd, Nat.cast_zero, add_zero]
        exact (Ordinal.le_mul_right (RnGammaZero.val (gammaTerm n)) omega0_pos).trans le_add_self
      exact h1.le.trans h2
    have hδ_lt : δ < (Γ₀ : Ord) * (ω : Ord) ^ lvlOrd (gammaTerm n) 0 :=
      hδξ.trans_le (hnorm.monotone hξ_le)
    exact ((add_lt_add_iff_left u).2 hδ_lt).trans_le hstep

theorem g0_gamma0_sq_dvd_mainLine (hR : presents (· ≤ 2) false rows) {c b d α β : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d)
    (hαβ : α < β) (hβc : β < c) (h2αβ : rows 2 α β) (h1βc : rows 1 β c) :
    (Γ₀ : Ord) ^ (2 : Ord) ∣ α :=
  dvd_of_forall_add_le (opow_pos (2 : Ord) isSuccLimit_gamma0.bot_lt)
    (g0_gamma0_sq_add_le_mainLine hR hcb hbd h2cb h1bd h2cd hαβ hβc h2αβ h1βc)

/-- **Wilken 2021 §3.1 line 1231 (`G₀` source `α = Γ₀² · ω`)**:
`∀ u < c, u + Γ₀² · ω ≤ c`, hence `Γ₀² · ω ∣ c` and `Γ₀² · ω ≤ c`. -/
theorem g0_sharp_source_add_le (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    ∀ u < c, u + (Γ₀ : Ord) ^ (2 : Ord) * ω ≤ c := by
  intro u hu
  refine add_mul_omega0_le_of_step (P := fun _ => True) hu trivial (fun v hvc _ => ?_)
  obtain ⟨α, β, hvα, hαβ, hβc, h2αβ, h1βc⟩ :=
    g0_alt_chain_reflect hR hcb hbd h2cb h1bd h2cd hvc
  have hstep := g0_gamma0_sq_add_le_mainLine hR hcb hbd h2cb h1bd h2cd hαβ hβc h2αβ h1βc v hvα
  exact ⟨α, hαβ.trans hβc, trivial, hstep⟩

theorem g0_sharp_source_gamma0_sq_mul_omega0_dvd (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) ^ (2 : Ord) * ω ∣ c :=
  dvd_of_forall_add_le
    (bot_lt_iff_ne_bot.2 (mul_ne_zero (opow_pos (2 : Ord) isSuccLimit_gamma0.bot_lt).ne' omega0_pos.ne'))
    (g0_sharp_source_add_le hR hcb hbd h2cb h1bd h2cd)

theorem g0_sharp_source_gamma0_sq_mul_omega0 (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) ^ (2 : Ord) * ω ≤ c :=
  Ordinal.le_of_dvd
    (Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcb h2cb).pos.ne'
    (g0_sharp_source_gamma0_sq_mul_omega0_dvd hR hcb hbd h2cb h1bd h2cd)

/-- **Wilken 2021 §3.1 line 1231 (`G₀` middle point `β = Γ₀² · (ω + 1)`)**:
`∀ y < b, y + Γ₀² ≤ b` and `Γ₀² · (ω + 1) ≤ b`. -/
theorem g0_sharp_mid_add_gamma0_sq_le (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    ∀ y < b, y + (Γ₀ : Ord) ^ (2 : Ord) ≤ b := by
  have hGpos : (0 : Ord) < Γ₀ := isSuccLimit_gamma0.bot_lt
  have hsq : (Γ₀ : Ord) ^ (2 : Ord) = (Γ₀ : Ord) * (ω : Ord) ^ (Γ₀ : Ord) := by
    rw [omega0_opow_gamma0, show (2 : Ord) = 1 + 1 by norm_num, opow_add, opow_one]
  rw [hsq]
  intro y hy
  refine le_of_forall_lt fun η hη => ?_
  rcases lt_add_cases hη with h | ⟨δ, hδ, rfl⟩
  · exact h.trans hy
  · have hnorm : Order.IsNormal (fun ξ : Ord => (Γ₀ : Ord) * (ω : Ord) ^ ξ) :=
      (Ordinal.isNormal_mul_right hGpos).comp (Ordinal.isNormal_opow one_lt_omega0)
    have hex : ∃ ξ < (Γ₀ : Ord), δ < (Γ₀ : Ord) * (ω : Ord) ^ ξ := by
      by_contra hall
      push Not at hall
      exact (not_le.2 hδ) ((Order.isNormal_iff.1 hnorm).2 Γ₀ isSuccLimit_gamma0 δ hall)
    obtain ⟨ξ, hξG, hδξ⟩ := hex
    rw [RnGammaZero.gamma0_eq_nfp] at hξG
    obtain ⟨n, hn⟩ := lt_nfp_iff.1 hξG
    -- Lift `AltChain rows n` cofinally into `d` via `c <₂ d`, applied at `b < d`.
    have hΦ : Ex rows (fun w z => ∃ α, w < α ∧ AltChain rows n α z) :=
      Ex.lt.comp (AltChain.ex n) (fun _ _ h => (AltChain.lt h).le)
    have hc_cof : ∀ u < c, ∃ γ < c, ∃ α, u < α ∧ AltChain rows n α γ := fun u hu => by
      obtain ⟨α, γ, huα, hγc, hchain, _⟩ :=
        g0_exists_altChain hR hcb hbd h2cb h1bd h2cd n u hu
      exact ⟨γ, hγc, α, huα, hchain⟩
    obtain ⟨γ, hγd, α, hbα, hchain⟩ := hΦ.lift hR h2cd hc_cof b hbd
    obtain ⟨hP, h1αγ⟩ := altChain_patBase hR hchain
    have hCov : Cov rows (gammaTerm (n + 1)) b d :=
      ⟨γ, ⟨α, hbα, ⟨γ, hP, le_rfl⟩, h1αγ⟩, hγd.le⟩
    have hstep := cov_target_add_mul_opow_le hR hGpos
      (fun b' h2 => g0_target_add_le hR hcb hbd h2cb h1bd h2cd h2)
      (RnGammaZero.val (gammaTerm (n + 1))) (gammaTerm (n + 1)) rfl
      hcb h2cb h1bd hCov y hy
    have hξ_le : ξ ≤ RnGammaZero.val (gammaTerm (n + 1)) := by
      have h1 : ξ < RnGammaZero.val (gammaTerm n) :=
        LT.lt.trans_le hn (iter_veblen_le_val_gammaTerm n)
      have h2 : RnGammaZero.val (gammaTerm n) ≤ RnGammaZero.val (gammaTerm (n + 1)) := by
        simp only [gammaTerm, RnGammaZero.val, add_zero]
        have h3 : RnGammaZero.val (gammaTerm n) ≤ lvlOrd (gammaTerm n) 0 := by
          simp only [lvlOrd, Nat.cast_zero, add_zero]
          exact (Ordinal.le_mul_right (RnGammaZero.val (gammaTerm n)) omega0_pos).trans le_add_self
        exact h3.trans (left_le_veblen _ 0)
      exact h1.le.trans h2
    have hδ_lt : δ < (Γ₀ : Ord) * (ω : Ord) ^ RnGammaZero.val (gammaTerm (n + 1)) :=
      hδξ.trans_le (hnorm.monotone hξ_le)
    exact ((add_lt_add_iff_left y).2 hδ_lt).trans_le hstep

theorem g0_sharp_mid_gamma0_sq (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) ^ (2 : Ord) * (ω + 1) ≤ b := by
  have hc := g0_sharp_source_gamma0_sq_mul_omega0 hR hcb hbd h2cb h1bd h2cd
  have hcb_gap := g0_sharp_mid_add_gamma0_sq_le hR hcb hbd h2cb h1bd h2cd c hcb
  calc (Γ₀ : Ord) ^ (2 : Ord) * (ω + 1)
      = (Γ₀ : Ord) ^ (2 : Ord) * ω + (Γ₀ : Ord) ^ (2 : Ord) := by rw [mul_add, mul_one]
    _ ≤ c + (Γ₀ : Ord) ^ (2 : Ord) := add_le_add hc le_rfl
    _ ≤ b := hcb_gap

/-- **Wilken 2021 §3.1 line 1231 (`G₀` top point `γ = Γ₀² · (ω + 1) + Γ₀`)**:
`Γ₀² · (ω + 1) + Γ₀ ≤ d`. -/
theorem g0_sharp_top_gamma0_sq (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) ^ (2 : Ord) * (ω + 1) + Γ₀ ≤ d := by
  have hb := g0_sharp_mid_gamma0_sq hR hcb hbd h2cb h1bd h2cd
  have hbd_gap := g0_target_add_le hR hcb hbd h2cb h1bd h2cd h2cd b hbd
  exact (add_le_add hb le_rfl).trans hbd_gap

/-- **`Γ₀² · (ω + 1) + Γ₀ ≤ V(G₀)` unconditionally**
(Wilken 2021 §3.1 line 1230–1235, closing A-R1133's multiplicative gap). -/
theorem g0_exact_wilken_lower_bound :
    (Γ₀ : Ord) ^ (2 : Ord) * (ω + 1) + Γ₀ ≤ g0Value := by
  obtain ⟨c, b, d, hcb, hbd, hd, h2cb, h1bd, h2cd⟩ :=
    exists_g0_of_g0Value RnWilken313.presents_rows
  exact (g0_sharp_top_gamma0_sq RnWilken313.presents_rows hcb hbd h2cb h1bd h2cd).trans hd

/-! ### 5. `R1Calculator` (`by decide`) verification of `< ε₀` shadows -/

section R1ShadowChecks

open R1Calculator

private def nOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def nTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def nOmega : ONote := ONote.oadd nOne 1 ONote.zero
private def nOmegaPlus1 : ONote := ONote.oadd nOne 1 nOne
private def nOmegaPlus2 : ONote := ONote.oadd nOne 1 nTwo
private def nOmega2 : ONote := ONote.oadd nOne 2 ONote.zero
private def nOmega2Plus1 : ONote := ONote.oadd nOne 2 nOne
private def nOmega2Plus2 : ONote := ONote.oadd nOne 2 nTwo
private def nOmega3 : ONote := ONote.oadd nOne 3 ONote.zero
private def nOmega3Plus1 : ONote := ONote.oadd nOne 3 nOne

/-- `< ε₀` shadow of `δ + ε₀ = γ + ε₀ · (ω + 1)` (`ε₀ ↦ 1`): `endpoint ω = ω + 1`. -/
theorem r1_shadow_omega :
    endpoint nOmega = nOmegaPlus1 ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaPlus1, by decide⟩ = true ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaPlus2, by decide⟩ = false := by decide

/-- `< ε₀` shadow of `β + β = α · ε₀ · 2` at `ε₀ ↦ ω`: `endpoint (ω · 2) = ω · 2 + 1`. -/
theorem r1_shadow_omega2 :
    endpoint nOmega2 = nOmega2Plus1 ∧
      intervalCheck ⟨nOmega2, by decide⟩ ⟨nOmega2Plus1, by decide⟩ = true ∧
      intervalCheck ⟨nOmega2, by decide⟩ ⟨nOmega2Plus2, by decide⟩ = false := by decide

/-- `< ε₀` shadow of `ω · 3`: `endpoint (ω · 3) = ω · 3 + 1`. -/
theorem r1_shadow_omega3 :
    endpoint nOmega3 = nOmega3Plus1 ∧
      intervalCheck ⟨nOmega3, by decide⟩ ⟨nOmega3Plus1, by decide⟩ = true := by decide

end R1ShadowChecks

end LogicUnity.CrossRepo.RnSharpGammaZero

#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.ex_reflect_rowOne_pred
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.ex_reflect_rowTwo_cov
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.patBase_add_mul_opow_le
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.cov_target_add_mul_opow_le
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.altChain_source_le
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.e4_source_le
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.e4_mid1_le
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.e4_mid2_le
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.e4_top_le
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.e4Code_pattern
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.veblen_eps0_zero_le_valueIndex_e4
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.e4_exact_wilken_lower_bound
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.g0_gamma0_sq_dvd_mainLine
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.g0_sharp_source_gamma0_sq_mul_omega0
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.g0_sharp_mid_gamma0_sq
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.g0_sharp_top_gamma0_sq
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.g0_exact_wilken_lower_bound
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.r1_shadow_omega
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.r1_shadow_omega2
#print axioms LogicUnity.CrossRepo.RnSharpGammaZero.r1_shadow_omega3
