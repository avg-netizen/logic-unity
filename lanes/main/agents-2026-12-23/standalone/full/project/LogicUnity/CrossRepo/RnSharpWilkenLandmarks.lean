-- Origin: logic-unity, module LogicUnity.CrossRepo.RnSharpWilkenLandmarks; 404 of 874 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-16.
import LogicUnity.CrossRepo.RnGammaZero
import LogicUnity.CrossRepo.RnVeblenOmega

/-! # RnSharpWilkenLandmarks

14 of the 59 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnSharpWilkenLandmarks:
`add_mul_omega0_le_of_step`, `isSuccLimit_gamma0`, `forkPos_add_mul_opow_le`, `g0_dvd_rowOne_pred`,
`g0_target_add_le`.
-/

namespace LogicUnity.CrossRepo.RnSharpWilkenLandmarks

open Classical OriginalProblems.Patterns Ordinal Proofs.N61

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)

open LogicUnity.CrossRepo.RnVeblenOmega

open LogicUnity.CrossRepo.RnGammaZero (AltChain AltChain.lt AltChain.ex g0_exists_altChain altChain_patBase veblen_dvd_patBase gammaTerm iter_veblen_le_val_gammaTerm lvlOrd lvlOrd_pos omega0_opow_gamma0 omega0_opow_veblen_of_pos g0Code g0Code_pattern g0Value g0Canon exists_g0_of_g0Value)

open LogicUnity.CrossRepo.RnKappaIndex

open LogicUnity.CrossRepo.RnCanonicalValueLimit

variable {rows : Rows}

/-- If `α ∣ x`, `α ∣ y`, and `x < y`, then `x + α ≤ y`. -/
theorem add_le_of_dvd_lt {α x y : Ord} (hx : α ∣ x) (hy : α ∣ y) (hxy : x < y) :
    x + α ≤ y := by
  rcases eq_or_ne α 0 with rfl | hα
  · simpa using hxy.le
  obtain ⟨q₁, rfl⟩ := hx
  obtain ⟨q₂, rfl⟩ := hy
  have hq : q₁ < q₂ := lt_of_not_ge fun h => (not_le.2 hxy) (mul_le_mul_right h α)
  have hq' : q₁ + 1 ≤ q₂ := Order.succ_le_of_lt hq
  calc α * q₁ + α = α * (q₁ + 1) := by rw [mul_add, mul_one]
    _ ≤ α * q₂ := mul_le_mul_right hq' α

/-- Iterated step lemma: if `P x` holds for `x < c` and every `v < c` satisfying `P` has a
successor `w < c` satisfying `P` with `v + δ ≤ w`, then `x + δ * ω ≤ c`. -/
theorem add_mul_omega0_le_of_step {P : Ord → Prop} {c x δ : Ord}
    (hx : x < c) (hPx : P x)
    (hstep : ∀ v < c, P v → ∃ w < c, P w ∧ v + δ ≤ w) :
    x + δ * ω ≤ c := by
  have hfin : ∀ k : ℕ, ∃ v < c, P v ∧ x + δ * (k : Ord) ≤ v := by
    intro k
    induction k with
    | zero => exact ⟨x, hx, hPx, by simp⟩
    | succ k ih =>
      obtain ⟨v, hvc, hPv, hv⟩ := ih
      obtain ⟨w, hwc, hPw, hw⟩ := hstep v hvc hPv
      refine ⟨w, hwc, hPw, ?_⟩
      calc x + δ * ((k + 1 : ℕ) : Ord)
          = x + δ * ((k : Ord) + 1) := by rw [Nat.cast_succ]
        _ = (x + δ * (k : Ord)) + δ := by rw [mul_add, mul_one, add_assoc]
        _ ≤ v + δ := add_le_add hv le_rfl
        _ ≤ w := hw
  refine le_of_forall_lt fun ξ hξ => ?_
  rcases lt_add_cases hξ with h | ⟨η, hη, rfl⟩
  · exact h.trans hx
  · rcases eq_or_ne δ 0 with rfl | hδ
    · simp at hη
    have hη' : η < ⨆ k : ℕ, δ * (k : Ord) := by
      rwa [← Ordinal.mul_iSup, Ordinal.iSup_natCast]
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hη'
    obtain ⟨v, hvc, -, hv⟩ := hfin k
    exact (((add_lt_add_iff_left x).2 hk).trans_le hv).trans hvc

/-- If `α` is a limit ordinal and for every `β < α` the multiples of `ω ^ β` are cofinal below `b`,
then `y + ω ^ α ≤ b` for every `y < b`. -/
theorem add_opow_le_of_cofinal {α b : Ord} (hα : Order.IsSuccLimit α)
    (hcof : ∀ β < α, ∀ u < b, ∃ x' < b, u < x' ∧ (ω : Ord) ^ β ∣ x') :
    ∀ y < b, y + (ω : Ord) ^ α ≤ b := by
  intro y hy
  refine le_of_forall_lt fun ξ hξ => ?_
  rcases lt_add_cases hξ with h | ⟨δ, hδ, rfl⟩
  · exact h.trans hy
  · have hex : ∃ β < α, δ < (ω : Ord) ^ β := by
      by_contra hall
      push Not at hall
      have hle : (ω : Ord) ^ α ≤ δ :=
        (Order.isNormal_iff.1 (Ordinal.isNormal_opow one_lt_omega0)).2 α hα δ hall
      exact (not_le.2 hδ) hle
    obtain ⟨β, hβα, hδβ⟩ := hex
    obtain ⟨x₁, hx₁b, hyx₁, hdvd₁⟩ := hcof β hβα y hy
    obtain ⟨x₂, hx₂b, hx₁x₂, hdvd₂⟩ := hcof β hβα x₁ hx₁b
    have hstep : x₁ + (ω : Ord) ^ β ≤ x₂ := add_le_of_dvd_lt hdvd₁ hdvd₂ hx₁x₂
    calc y + δ ≤ x₁ + δ := add_le_add hyx₁.le le_rfl
      _ < x₁ + (ω : Ord) ^ β := (add_lt_add_iff_left x₁).2 hδβ
      _ ≤ x₂ := hstep
      _ < b := hx₂b

/-- `Γ₀` is a limit ordinal. -/
theorem isSuccLimit_gamma0 : Order.IsSuccLimit (Γ₀ : Ord) := by
  rw [← omega0_opow_gamma0]
  have hpos : (0 : Ord) < Γ₀ := by
    rw [RnGammaZero.gamma0_eq_nfp]
    exact lt_nfp_iff.2 ⟨1, veblen_pos (o := 0) (a := 0)⟩
  exact Ordinal.isSuccLimit_opow_left isSuccLimit_omega0 hpos.ne'

/-- Any proper `<₂`-source `c <₂ b` has cofinal `<₁`-predecessors: for every `u < c` there exists
`y < c` with `u < y` and `rows 1 y c`. -/
theorem rowTwo_reflect_rowOne_pred (hR : presents (· ≤ 2) false rows) {c b u : Ord}
    (hcb : c < b) (h2cb : rows 2 c b) (hu : u < c) :
    ∃ y < c, u < y ∧ rows 1 y c := by
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  have h1cb : rows 1 c b := rowOne_of_rowTwo hR h2cb
  have hlimc : Order.IsSuccLimit c :=
    Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcb h2cb
  -- Variables in [1, 1] + 1: 0 = z, 1 = y, 2 = u.
  let mat : Matrix :=
    .conj (.neg (.le 1 2))
      (.neg (.conj (.le 1 0) (.neg (.row 1 1 0))))
  have hscope : mat.inScope ([1, 1].sum + 1) := by simp [mat, Matrix.inScope]
  let v : ℕ → Ord := fun _ => u
  have hv : ∀ i < 1, v i < c := fun _ _ => hu
  have hsat_b : sigma rows (· ≤ 2) false b mat [1, 1] v := by
    simp only [sigma]
    refine ⟨fun _ => c, fun _ => hcb, ?_⟩
    rintro ⟨w, hw, hnot⟩
    apply hnot
    simp only [mat, Matrix.eval, v, not_le, not_and]
    refine ⟨hu, fun hle h => h (by decide) (rowOne_between hR (by decide) hle (hw 0).le h1cb)⟩
  have hsat_c : sigma rows (· ≤ 2) false c mat [1, 1] v :=
    (((hR.2 2 (by decide) h2 c b).mp h2cb).2 [1, 1] (by simp) 1 mat hscope v hv).mpr hsat_b
  simp only [sigma] at hsat_c
  obtain ⟨a, ha, hall⟩ := hsat_c
  have hstep : ∀ z < c, u < a 0 ∧ (a 0 ≤ z → rows 1 (a 0) z) := by
    intro z hz
    by_contra hbad
    apply hall
    refine ⟨fun _ => z, fun _ => hz, ?_⟩
    simpa [mat, Matrix.eval, v] using hbad
  have h0 := hstep (a 0) (ha 0)
  have h1yc : rows 1 (a 0) c := by
    refine closed hR (a 0) c (ha 0).le fun γ hγ => ?_
    let z := max (a 0) (Order.succ γ)
    have hzc : z < c := max_lt (ha 0) (hlimc.succ_lt hγ)
    exact ⟨z, (Order.lt_succ γ).trans_le (le_max_right _ _), hzc,
      (hstep z hzc).2 (le_max_left _ _)⟩
  exact ⟨a 0, ha 0, h0.1, h1yc⟩

/-- Unpack `ForkPos rows n c b` into a strictly increasing sequence of `n + 1` targets
`y 0 < y 1 < ... < y n = b` above `c`, each with `rows 2 c (y i)`. -/
theorem forkPos_to_vec : ∀ {n : ℕ} {c b : Ord}, ForkPos rows n c b →
    ∃ y : Fin (n + 1) → Ord,
      c < y ⟨0, Nat.succ_pos _⟩ ∧
      (∀ i : Fin n, y ⟨i.val, by omega⟩ < y ⟨i.val + 1, by omega⟩) ∧
      (∀ i : Fin (n + 1), rows 2 c (y i)) ∧
      y ⟨n, by omega⟩ = b
  | 0, _, b, ⟨hcb, h2⟩ =>
    ⟨fun _ => b, hcb, fun i => Fin.elim0 i, fun _ => h2, rfl⟩
  | k + 1, c, b, ⟨⟨b', hf', hb'b⟩, h2cb⟩ => by
    obtain ⟨y', hy'0, hy'inc, hy'2, hy'top⟩ := forkPos_to_vec hf'
    refine ⟨fun i => if h : i.val < k + 1 then y' ⟨i.val, h⟩ else b, ?_, ?_, ?_, ?_⟩
    · simp only [Nat.succ_pos, dite_true]; exact hy'0
    · intro i
      by_cases hi : i.val < k
      · have hi1 : i.val + 1 < k + 1 := by omega
        have hi0 : i.val < k + 1 := by omega
        simp only [hi0, hi1, dite_true]
        exact hy'inc ⟨i.val, hi⟩
      · have heq : i.val = k := by omega
        have hi0 : i.val < k + 1 := by omega
        have hi1 : ¬ (i.val + 1 < k + 1) := by omega
        simp only [hi0, hi1, dite_true, dite_false]
        have htop' : y' ⟨i.val, hi0⟩ = b' := by
          convert hy'top using 2; exact Fin.ext heq
        rw [htop']; exact hb'b
    · intro i
      by_cases hi : i.val < k + 1
      · simp only [hi, dite_true]; exact hy'2 ⟨i.val, hi⟩
      · simp only [hi, dite_false]; exact h2cb
    · simp

/-- Pack a strictly increasing sequence `y 0 < ... < y n` above `c` with `rows 2 c (y i)`
into `ForkPos rows n c (y n)`. -/
theorem forkPos_of_vec : ∀ {n : ℕ} {c : Ord} (y : Fin (n + 1) → Ord),
    c < y ⟨0, Nat.succ_pos _⟩ →
    (∀ i : Fin n, y ⟨i.val, by omega⟩ < y ⟨i.val + 1, by omega⟩) →
    (∀ i : Fin (n + 1), rows 2 c (y i)) →
    ForkPos rows n c (y ⟨n, by omega⟩)
  | 0, _, y, h0, _, h2 => ⟨h0, h2 ⟨0, Nat.succ_pos _⟩⟩
  | k + 1, c, y, h0, hinc, h2 => by
    let y' : Fin (k + 1) → Ord := fun i => y ⟨i.val, by omega⟩
    have hf' : ForkPos rows k c (y' ⟨k, by omega⟩) :=
      forkPos_of_vec y' h0 (fun i => hinc ⟨i.val, by omega⟩) (fun i => h2 ⟨i.val, by omega⟩)
    exact ⟨⟨y' ⟨k, by omega⟩, hf', hinc ⟨k, by omega⟩⟩, h2 ⟨k + 1, by omega⟩⟩

/-- Helper: conjunction over `0 ≤ i < m` of matrices. -/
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

/-- **`Σ₂`-reflection of `(n + 1)`-forks.** If `ForkPos rows (n + 1) c b` and `u < c`, then there
exist `c' < c` and `b' < c` with `u < c'`, `rows 1 c' c`, and `ForkPos rows n c' b'`. -/
theorem forkPos_reflect_below (hR : presents (· ≤ 2) false rows) {n : ℕ} {c b u : Ord}
    (hf : ForkPos rows (n + 1) c b) (hu : u < c) :
    ∃ c' b', u < c' ∧ c' < c ∧ b' < c ∧ rows 1 c' c ∧ ForkPos rows n c' b' := by
  obtain ⟨⟨b₀, hf₀, hb₀b⟩, h2cb⟩ := hf
  have hcb : c < b := (ForkPos.lt hf₀).trans hb₀b
  have h1cb : rows 1 c b := rowOne_of_rowTwo hR h2cb
  have hlimc : Order.IsSuccLimit c :=
    Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcb h2cb
  obtain ⟨y, hy0, hyinc, hy2, hytop⟩ := forkPos_to_vec hf₀
  have hyltb : ∀ i : Fin (n + 1), y i < b := by
    intro i
    have hle : y i ≤ y ⟨n, by omega⟩ := by
      suffices ∀ (k : ℕ) (hk : k ≤ n), y ⟨k, by omega⟩ ≤ y ⟨n, by omega⟩ from
        this i.val (Nat.lt_succ_iff.1 i.isLt)
      intro k hk
      induction h : n - k generalizing k with
      | zero =>
        have hk' : k = n := by omega
        subst hk'; exact le_rfl
      | succ d ih =>
        have hlt : y ⟨k, by omega⟩ < y ⟨k + 1, by omega⟩ := hyinc ⟨k, by omega⟩
        exact hlt.le.trans (ih (k + 1) (by omega) (by omega))
    exact hle.trans_lt (hytop ▸ hb₀b)
  -- Quantifier blocks `[n + 2, 1]` with 1 parameter `u`:
  -- index 0 = z, index 1 = c', indices 2 .. n+2 = y_0 .. y_n, index n+3 = u.
  let mat : Matrix :=
    .conj (.neg (.le 1 (n + 3)))
      (.conj (.neg (.le 2 1))
        (.conj (conjFor (fun i => .neg (.le (i + 3) (i + 2))) n)
          (.conj (conjFor (fun i => .row 2 1 (i + 2)) (n + 1))
            (.neg (.conj (.le 1 0) (.neg (.row 1 1 0)))))))
  have hscope : mat.inScope ([n + 2, 1].sum + 1) := by
    have hsum : ([n + 2, 1] : List ℕ).sum + 1 = n + 4 := by simp
    rw [hsum]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      conjFor_scope (by omega) (fun i hi => ⟨by omega, by omega⟩),
      conjFor_scope (by omega) (fun i hi => ⟨by omega, by omega⟩),
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
  let v : ℕ → Ord := fun _ => u
  have hv : ∀ i < 1, v i < c := fun _ _ => hu
  let witness : Fin (n + 2) → Ord := fun i =>
    if h : i.val = 0 then c else y ⟨i.val - 1, by omega⟩
  have hsat_b : sigma rows (· ≤ 2) false b mat [n + 2, 1] v := by
    simp only [sigma]
    refine ⟨witness, ?_, ?_⟩
    · intro i
      by_cases hi : i.val = 0
      · simp only [witness, hi, dite_true]; exact hcb
      · simp only [witness, hi, dite_false]; exact hyltb _
    · rintro ⟨w, hw, hnot⟩
      apply hnot
      -- Evaluate `mat` on the combined assignment.
      let env : ℕ → Ord := fun i =>
        if h : i < 1 then w ⟨i, h⟩
        else if h' : i - 1 < n + 2 then witness ⟨i - 1, h'⟩
        else v (i - 1 - (n + 2))
      have he0 : env 0 = w 0 := by simp [env]
      have he1 : env 1 = c := by simp [env, witness]
      have heu : env (n + 3) = u := by simp [env, v]
      have hey : ∀ i (hi : i < n + 1), env (i + 2) = y ⟨i, hi⟩ := by
        intro i hi
        have h1 : ¬ (i + 2 < 1) := by omega
        have h2 : i + 2 - 1 < n + 2 := by omega
        have h3 : ¬ (i + 2 - 1 = 0) := by omega
        simp only [env, h1, h2, dite_false, dite_true, witness, h3]
        congr 1
      change mat.eval rows (· ≤ 2) false env
      simp only [mat, Matrix.eval, conjFor_eval, he0, he1, heu, not_le, not_and]
      refine ⟨hu, ?_, ?_, ?_,
        fun hle h => h (by decide) (rowOne_between hR (by decide) hle (hw 0).le h1cb)⟩
      · rw [hey 0 (Nat.succ_pos _)]; exact hy0
      · intro i hi
        rw [hey (i + 1) (by omega), hey i (by omega)]
        exact hyinc ⟨i, hi⟩
      · intro i hi
        rw [hey i hi]
        exact ⟨by decide, hy2 ⟨i, hi⟩⟩
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  have hsat_c : sigma rows (· ≤ 2) false c mat [n + 2, 1] v :=
    (((hR.2 2 (by decide) h2 c b).mp h2cb).2 [n + 2, 1] (by simp) 1 mat hscope v hv).mpr hsat_b
  simp only [sigma] at hsat_c
  obtain ⟨a, ha, hall⟩ := hsat_c
  have hstep : ∀ z < c,
      u < a ⟨0, by omega⟩ ∧
      a ⟨0, by omega⟩ < a ⟨1, by omega⟩ ∧
      (∀ (i : ℕ) (hi : i < n), a ⟨i + 1, by omega⟩ < a ⟨i + 2, by omega⟩) ∧
      (∀ (i : ℕ) (hi : i < n + 1), rows 2 (a ⟨0, by omega⟩) (a ⟨i + 1, by omega⟩)) ∧
      (a ⟨0, by omega⟩ ≤ z → rows 1 (a ⟨0, by omega⟩) z) := by
    intro z hz
    by_contra hbad
    apply hall
    refine ⟨fun _ => z, fun _ => hz, ?_⟩
    let env : ℕ → Ord := fun i =>
      if h : i < 1 then z
      else if h' : i - 1 < n + 2 then a ⟨i - 1, h'⟩
      else v (i - 1 - (n + 2))
    have he0 : env 0 = z := by simp [env]
    have he1 : env 1 = a ⟨0, by omega⟩ := by simp [env]
    have heu : env (n + 3) = u := by simp [env, v]
    have hea : ∀ i (hi : i < n + 1), env (i + 2) = a ⟨i + 1, by omega⟩ := by
      intro i hi
      have h1 : ¬ (i + 2 < 1) := by omega
      have h2 : i + 2 - 1 < n + 2 := by omega
      simp only [env, h1, h2, dite_false, dite_true]
      congr 1
    change ¬ mat.eval rows (· ≤ 2) false env
    intro hm
    apply hbad
    simp only [mat, Matrix.eval, conjFor_eval, he0, he1, heu, not_le, not_and] at hm
    refine ⟨hm.1, ?_, ?_, ?_, fun hle => by
      by_contra hnr
      exact hm.2.2.2.2 hle (fun _ => hnr)⟩
    · simpa [hea 0 (Nat.succ_pos _)] using hm.2.1
    · intro i hi
      have := hm.2.2.1 i hi
      rwa [hea (i + 1) (by omega), hea i (by omega)] at this
    · intro i hi
      have := (hm.2.2.2.1 i hi).2
      rwa [hea i hi] at this
  have h0 := hstep (a ⟨0, by omega⟩) (ha ⟨0, by omega⟩)
  have h1c'c : rows 1 (a ⟨0, by omega⟩) c := by
    refine closed hR (a ⟨0, by omega⟩) c (ha ⟨0, by omega⟩).le fun γ hγ => ?_
    let z := max (a ⟨0, by omega⟩) (Order.succ γ)
    have hzc : z < c := max_lt (ha ⟨0, by omega⟩) (hlimc.succ_lt hγ)
    exact ⟨z, (Order.lt_succ γ).trans_le (le_max_right _ _), hzc,
      (hstep z hzc).2.2.2.2 (le_max_left _ _)⟩
  let y' : Fin (n + 1) → Ord := fun i => a ⟨i.val + 1, by omega⟩
  have hfork' : ForkPos rows n (a ⟨0, by omega⟩) (y' ⟨n, by omega⟩) :=
    forkPos_of_vec y' h0.2.1 (fun i => h0.2.2.1 i.val i.isLt)
      (fun i => h0.2.2.2.1 i.val i.isLt)
  exact ⟨a ⟨0, by omega⟩, y' ⟨n, by omega⟩, h0.1, ha ⟨0, by omega⟩,
    ha ⟨n + 1, by omega⟩, h1c'c, hfork'⟩

/-- **Inductive multiplicative lower bound for `(n + 1)`-forks.**
If `ForkPos rows n c b` and `α` divides every positive `<₁`-predecessor of `c`, then
`u + α * ω ^ (n + 1) ≤ c` for every `u < c`. -/
theorem forkPos_add_mul_opow_le (hR : presents (· ≤ 2) false rows) {α : Ord} :
    ∀ {n : ℕ} {c b : Ord}, ForkPos rows n c b →
      (∀ y, 0 < y → y ≤ c → rows 1 y c → α ∣ y) →
      ∀ u < c, u + α * (ω : Ord) ^ ((n + 1 : ℕ) : Ord) ≤ c
  | 0, c, b, hf, hdvd, u, hu => by
    obtain ⟨y₀, hy₀c, huy₀, h1y₀⟩ :=
      rowTwo_reflect_rowOne_pred hR (ForkPos.lt hf) (ForkPos.rowTwo hf) hu
    have hy₀pos : 0 < y₀ := lt_of_le_of_lt zero_le huy₀
    have hmul : y₀ + α * ω ≤ c :=
      add_mul_omega0_le_of_step (P := fun v => 0 < v ∧ rows 1 v c) hy₀c ⟨hy₀pos, h1y₀⟩
        (fun v hvc ⟨hvpos, h1v⟩ => by
          obtain ⟨w, hwc, hvw, h1w⟩ :=
            rowTwo_reflect_rowOne_pred hR (ForkPos.lt hf) (ForkPos.rowTwo hf) hvc
          have hwpos : 0 < w := hvpos.trans hvw
          exact ⟨w, hwc, ⟨hwpos, h1w⟩,
            add_le_of_dvd_lt (hdvd v hvpos hvc.le h1v) (hdvd w hwpos hwc.le h1w) hvw⟩)
    simpa [Nat.cast_one, opow_one] using (add_le_add huy₀.le le_rfl).trans hmul
  | k + 1, c, b, hf, hdvd, u, hu => by
    have hmul : u + (α * (ω : Ord) ^ ((k + 1 : ℕ) : Ord)) * ω ≤ c :=
      add_mul_omega0_le_of_step (P := fun _ => True) hu trivial (fun v hvc _ => by
        obtain ⟨c', b', hvc', hc'c, _, h1c'c, hfork'⟩ := forkPos_reflect_below hR hf hvc
        have hdvd' : ∀ y, 0 < y → y ≤ c' → rows 1 y c' → α ∣ y := fun y hypos hyc' h1yc' =>
          hdvd y hypos (hyc'.trans hc'c.le) (presented_row_trans hR (by decide) h1yc' h1c'c)
        exact ⟨c', hc'c, trivial, forkPos_add_mul_opow_le hR hfork' hdvd' v hvc'⟩)
    have hexp : (ω : Ord) ^ ((k + 1 : ℕ) : Ord) * ω = (ω : Ord) ^ ((k + 2 : ℕ) : Ord) := by
      rw [← opow_add_one, ← Nat.cast_succ]
    rwa [mul_assoc, hexp] at hmul

/-- Every `G₀`-configuration (`c <₂ b <₁ d ∧ c <₂ d`) satisfies `Γ₀ ∣ y` for all `y ≤ c` with
`rows 1 y c`. -/
theorem g0_dvd_rowOne_pred (hR : presents (· ≤ 2) false rows) {c b d y : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d)
    (hyc : y ≤ c) (h1yc : rows 1 y c) :
    (Γ₀ : Ord) ∣ y := by
  rw [← omega0_opow_gamma0]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  rw [RnGammaZero.gamma0_eq_nfp] at hβ
  obtain ⟨n, hn⟩ := lt_nfp_iff.1 hβ
  obtain ⟨α₀, γ₀, huα₀, hγ₀c, hchain₀, _⟩ :=
    g0_exists_altChain hR hcb hbd h2cb h1bd h2cd n u (hu.trans_le hyc)
  have hΦ : Ex rows (fun w z => ∃ x, w < x ∧ AltChain rows n x z) :=
    Ex.lt.comp (AltChain.ex n) (fun _ _ h => (AltChain.lt h).le)
  obtain ⟨γ, hγy, α, huα, hchain⟩ := hΦ.reflect hR h1yc hu ⟨γ₀, hγ₀c, α₀, huα₀, hchain₀⟩
  have hP := (altChain_patBase hR hchain).1
  have hvd : veblen (lvlOrd (gammaTerm n) 0) 0 ∣ α := veblen_dvd_patBase hR hP
  have hβ_le : β ≤ veblen (lvlOrd (gammaTerm n) 0) 0 := by
    have h1 : β < RnGammaZero.val (gammaTerm n) :=
      LT.lt.trans_le hn (iter_veblen_le_val_gammaTerm n)
    have h2 : RnGammaZero.val (gammaTerm n) ≤ lvlOrd (gammaTerm n) 0 := by
      simp only [lvlOrd, Nat.cast_zero, add_zero]
      exact (Ordinal.le_mul_right (RnGammaZero.val (gammaTerm n)) omega0_pos).trans le_add_self
    exact h1.le.trans (h2.trans (left_le_veblen _ 0))
  have hopow : (ω : Ord) ^ β ∣ veblen (lvlOrd (gammaTerm n) 0) 0 := by
    rw [← omega0_opow_veblen_of_pos (lvlOrd_pos (gammaTerm n) 0) 0]
    exact opow_dvd_opow ω hβ_le
  exact ⟨α, huα, (AltChain.lt hchain).trans hγy, hopow.trans hvd⟩

/-- **`Π₂`-lifted target gap for `G₀`:**
If `c <₂ b <₁ d ∧ c <₂ d`, then for ANY `b'` with `rows 2 c b'` and ANY `y < b'`,
`y + Γ₀ ≤ b'`. -/
theorem g0_target_add_le (hR : presents (· ≤ 2) false rows) {c b d b' : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d)
    (h2cb' : rows 2 c b') :
    ∀ y < b', y + (Γ₀ : Ord) ≤ b' := by
  rw [← omega0_opow_gamma0]
  refine add_opow_le_of_cofinal isSuccLimit_gamma0 fun β hβ => ?_
  rw [RnGammaZero.gamma0_eq_nfp] at hβ
  obtain ⟨n, hn⟩ := lt_nfp_iff.1 hβ
  have hΦ : Ex rows (fun w z => ∃ x, w < x ∧ AltChain rows n x z) :=
    Ex.lt.comp (AltChain.ex n) (fun _ _ h => (AltChain.lt h).le)
  have hc_cof : ∀ u < c, ∃ γ < c, ∃ α, u < α ∧ AltChain rows n α γ := fun u hu => by
    obtain ⟨α, γ, huα, hγc, hchain, _⟩ :=
      g0_exists_altChain hR hcb hbd h2cb h1bd h2cd n u hu
    exact ⟨γ, hγc, α, huα, hchain⟩
  have hb'_cof := hΦ.lift hR h2cb' hc_cof
  intro u hu
  obtain ⟨γ, hγb', α, huα, hchain⟩ := hb'_cof u hu
  have hP := (altChain_patBase hR hchain).1
  have hvd : veblen (lvlOrd (gammaTerm n) 0) 0 ∣ α := veblen_dvd_patBase hR hP
  have hβ_le : β ≤ veblen (lvlOrd (gammaTerm n) 0) 0 := by
    have h1 : β < RnGammaZero.val (gammaTerm n) :=
      LT.lt.trans_le hn (iter_veblen_le_val_gammaTerm n)
    have h2 : RnGammaZero.val (gammaTerm n) ≤ lvlOrd (gammaTerm n) 0 := by
      simp only [lvlOrd, Nat.cast_zero, add_zero]
      exact (Ordinal.le_mul_right (RnGammaZero.val (gammaTerm n)) omega0_pos).trans le_add_self
    exact h1.le.trans (h2.trans (left_le_veblen _ 0))
  have hopow : (ω : Ord) ^ β ∣ veblen (lvlOrd (gammaTerm n) 0) 0 := by
    rw [← omega0_opow_veblen_of_pos (lvlOrd_pos (gammaTerm n) 0) 0]
    exact opow_dvd_opow ω hβ_le
  exact ⟨α, (AltChain.lt hchain).trans hγb', huα, hopow.trans hvd⟩

end LogicUnity.CrossRepo.RnSharpWilkenLandmarks
