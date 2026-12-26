-- Origin: logic-unity, module LogicUnity.CrossRepo.RnSharpGammaZero; 556 of 989 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RnSharpWilkenLandmarks

/-! # RnSharpGammaZero

17 of the 57 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnSharpGammaZero:
`g0_sharp_top_gamma0_sq`.
-/

namespace LogicUnity.CrossRepo.RnSharpGammaZero

open Classical OriginalProblems.Patterns Ordinal Proofs.N61

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift ren ren_eval ren_scope eval_congr rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)

open LogicUnity.CrossRepo.RnVeblenOmega (ForkPos)

open LogicUnity.CrossRepo.RnGammaZero (GTm PatBase PatBase.ex PatBase.lt PatBase.rowOne Cov Cov.ex Cov.le Cov.lt_of_ne_nil dom rank patBase_exists_cov_at patBase_below_of_cov veblen_dvd_patBase lvlOrd lvlOrd_pos level_lt_omega0_mul one_add_omega0_mul_of_pos lt_omega0_mul_split val_pos_of_ne_nil omega0_opow_gamma0 omega0_opow_veblen_of_pos gammaTerm iter_veblen_le_val_gammaTerm AltChain AltChain.lt AltChain.ex altChain_patBase g0_alt_chain_reflect g0_exists_altChain g0Code g0Code_pattern g0Value g0Canon exists_g0_of_g0Value)

open LogicUnity.CrossRepo.RnSharpWilkenLandmarks (add_le_of_dvd_lt add_mul_omega0_le_of_step add_opow_le_of_cofinal isSuccLimit_gamma0 forkPos_add_mul_opow_le g0_dvd_rowOne_pred g0_target_add_le)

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

end LogicUnity.CrossRepo.RnSharpGammaZero
