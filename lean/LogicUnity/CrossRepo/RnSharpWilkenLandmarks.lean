import LogicUnity.CrossRepo.RnVeblenOmega
import LogicUnity.CrossRepo.RnGammaZero
import R1Calculator.Correctness

/-!
# Sharp Wilken 2021 §3.1 Lower Bounds for `(n+1)`-Forks, `Q₂`, `P₃`, and `G₀` in Pure `R₂`

Unconditionally from `presents (· ≤ 2) false rows` alone (with no external `Wilken2021` or
`O13Gain2` machinery), this module sharpens the pure-`R₂` lower bounds of `RnVeblenOmega`
(`φ(n+1, 0) ≤ c`, `φ(ω, 0) < V(P₃)`) and `RnGammaZero` (`Γ₀ < V(G₀)`) to match the exact
multiplicative and additive landmark formulas of Wilken 2021 §3.1 (`µ_{φ(n+1,0)} = ω^(n+1)`,
`µ_{φ(ω,0)} = ω^ω`):

1. **`<₁`-predecessor divisibility** (`fork_dvd_rowOne_pred`, `p3_dvd_rowOne_pred`,
   `g0_dvd_rowOne_pred`): for every `y ≤ c` with `rows 1 y c`, the corresponding Veblen/Γ₀
   unit divides `y`.
2. **`Σ₂`-reflection of `(n+1)`-forks & inductive multiplicative bound** (`forkPos_reflect_below`,
   `forkPos_add_mul_opow_le`): if `α` divides every positive `<₁`-predecessor of `c` and
   `ForkPos rows n c b`, then `α * ω ^ (n + 1) ≤ c`.
3. **`Π₂`-upward transfer (`Ex.lift`) for target gaps** (`fork_target_add_le`, `p3_target_add_le`,
   `g0_target_add_le`): for every `b'` with `rows 2 c b'` and every `y < b'`, `y + α ≤ b'`.
4. **Sharp unconditional landmarks**:
   - `(n+1)`-forks (`ForkPos rows n c b`):
     `φ(n + 1, 0) * ω ^ (n + 1) ≤ c` and `φ(n + 1, 0) * (ω ^ (n + 1) + (n + 1)) ≤ b`.
   - `Q₂` (`0 <₂ 1, 0 <₂ 2`, Wilken 2021 §3.1 line 1212–1213):
     `φ(2, 0) ≤ ι(V(Q₂))` and `φ(2, 0) * (ω ^ 2 + 2) ≤ V(Q₂)`.
   - `P₃ = D_lim` (`0 <₂ 1 <₁ 2`, Wilken 2021 §3.1 line 1215):
     `φ(ω, 0) * (ω ^ ω + ω) + 1 ≤ V(P₃) = V(D_lim)`.
   - `G₀` (`0 <₂ 1 <₁ 2 ∧ 0 <₂ 2`, Wilken 2021 §3.1 line 1235):
     `Γ₀ * ω ^ ω ≤ c`, `Γ₀ * (ω ^ ω + ω) ≤ b`, `Γ₀ * (ω ^ ω + ω) + Γ₀ ≤ d ≤ V(G₀)`.
5. **`R1Calculator` (`by decide`) verification** of the `< ε₀` (`φ(0, 0) = 1`) shadows:
   `endpoint ω = ω + 1`, `endpoint ω² = ω² + 2`, `endpoint ω³ = ω³ + 3`,
   `endpoint (ω^ω) = ω^ω + ω + 1`.

*Scope note*: All main inequalities below are unconditional **lower bounds**. Matching upper
bounds (which would upgrade `≤` to `=`, e.g. `V(Q₂) = φ(2, 0) · (ω² + 2)` and
`V(P₃) = φ(ω, 0) · (ω^ω + ω) + 1`) are not proved here; and for `G₀`, Wilken 2021 line 1235
predicts `Γ₀² · (ω + 1) + Γ₀`, whereas finite alternating chains give `Γ₀ · (ω^ω + ω) + Γ₀`.
-/

namespace LogicUnity.CrossRepo.RnSharpWilkenLandmarks

open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open LogicUnity.CrossRepo.RnVeblenOmega
open LogicUnity.CrossRepo.RnGammaZero (AltChain AltChain.lt AltChain.ex g0_exists_altChain
  altChain_patBase veblen_dvd_patBase gammaTerm iter_veblen_le_val_gammaTerm
  lvlOrd lvlOrd_pos omega0_opow_gamma0 omega0_opow_veblen_of_pos
  g0Code g0Code_pattern g0Value g0Canon exists_g0_of_g0Value)
open LogicUnity.CrossRepo.RnSigmaRefutation (q2Code q2Code_pattern q2Value q2Value_attained
  RealizesQ2 p3Value dlimValue p3Value_attained p3Value_eq_dlimValue)
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnCanonicalValueLimit

variable {rows : Rows}

/-! ### 1. Ordinal arithmetic and cofinality helpers -/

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

/-- Every `veblen a b` with `0 < a` is a limit ordinal. -/
theorem isSuccLimit_veblen_of_pos {a : Ord} (ha : 0 < a) (b : Ord) :
    Order.IsSuccLimit (veblen a b) := by
  have h1 : (ω : Ord) ^ veblen a b = veblen a b := opow_veblen_of_pos ha b
  rw [← h1]
  exact Ordinal.isSuccLimit_opow_left isSuccLimit_omega0 (veblen_pos (o := a) (a := b)).ne'

/-- `Γ₀` is a limit ordinal. -/
theorem isSuccLimit_gamma0 : Order.IsSuccLimit (Γ₀ : Ord) := by
  rw [← omega0_opow_gamma0]
  have hpos : (0 : Ord) < Γ₀ := by
    rw [RnGammaZero.gamma0_eq_nfp]
    exact lt_nfp_iff.2 ⟨1, veblen_pos (o := 0) (a := 0)⟩
  exact Ordinal.isSuccLimit_opow_left isSuccLimit_omega0 hpos.ne'

/-- Helper: if `0 < α` and `∀ n : ℕ, α * ω ^ (n + 1) ≤ c`, then `α * ω ^ ω ≤ c`. -/
private theorem mul_opow_omega0_le_of_nat {α c : Ord} (hα : 0 < α)
    (hfin : ∀ n : ℕ, α * (ω : Ord) ^ ((n + 1 : ℕ) : Ord) ≤ c) :
    α * (ω : Ord) ^ ω ≤ c := by
  have hnorm : Order.IsNormal (fun x : Ord => α * (ω : Ord) ^ x) :=
    (Ordinal.isNormal_mul_right hα).comp (Ordinal.isNormal_opow one_lt_omega0)
  refine (Order.isNormal_iff.1 hnorm).2 ω isSuccLimit_omega0 c fun β hβ => ?_
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hβ
  have hle : (n : Ord) ≤ ((n + 1 : ℕ) : Ord) := by
    rw [Nat.cast_succ]; exact le_self_add
  exact (mul_le_mul_right (Ordinal.opow_le_opow_right omega0_pos hle) α).trans (hfin n)

/-! ### 2. `Σ₂`-reflection of `<₁`-predecessors and `(n+1)`-forks -/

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

/-- Corollary at `u = 0`: `α * ω ^ (n + 1) ≤ c`. -/
theorem forkPos_mul_opow_le (hR : presents (· ≤ 2) false rows) {α : Ord} {n : ℕ} {c b : Ord}
    (hf : ForkPos rows n c b)
    (hdvd : ∀ y, 0 < y → y ≤ c → rows 1 y c → α ∣ y) :
    α * (ω : Ord) ^ ((n + 1 : ℕ) : Ord) ≤ c := by
  have hcpos : 0 < c :=
    (Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide)
      (ForkPos.lt hf) (ForkPos.rowTwo hf)).bot_lt
  simpa using forkPos_add_mul_opow_le hR hf hdvd 0 hcpos

/-- Target-offset lemma for `(k + 1)`-forks: if every `b'` with `rows 2 c b'` satisfies
`y + α ≤ b'` for all `y < b'`, then `ForkPos rows k c b → c + α * (k + 1) ≤ b`. -/
theorem forkPos_target_offset_le {α c : Ord}
    (hgap : ∀ b', rows 2 c b' → ∀ y < b', y + α ≤ b') :
    ∀ {k : ℕ} {b : Ord}, ForkPos rows k c b → c + α * ((k + 1 : ℕ) : Ord) ≤ b
  | 0, b, ⟨hcb, h2cb⟩ => by
    simpa [Nat.cast_one, mul_one] using hgap b h2cb c hcb
  | k + 1, b, ⟨⟨b', hf', hb'b⟩, h2cb⟩ => by
    have ih := forkPos_target_offset_le hgap hf'
    have hstep := hgap b h2cb b' hb'b
    calc c + α * ((k + 2 : ℕ) : Ord)
        = c + α * (((k + 1 : ℕ) : Ord) + 1) := by rw [Nat.cast_succ]
      _ = (c + α * ((k + 1 : ℕ) : Ord)) + α := by rw [mul_add, mul_one, add_assoc]
      _ ≤ b' + α := add_le_add ih le_rfl
      _ ≤ b := hstep

/-- `Σ₁`-reflection of `<₂`-targets below `b` in any `P₃`-configuration `c <₂ b <₁ d`:
for every `y < b`, there exists `b' < b` with `y < b'` and `rows 2 c b'`. -/
theorem p3_reflect_rowTwo_below (hR : presents (· ≤ 2) false rows) {c b d y : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (hy : y < b) :
    ∃ b' < b, y < b' ∧ rows 2 c b' := by
  -- Blocks `[1]` with 2 parameters: index 0 = x, index 1 = c, index 2 = y.
  let mat : Matrix := .neg (.conj (.neg (.le 0 2)) (.row 2 1 0))
  have hscope : mat.inScope ([1].sum + 2) := by simp [mat, Matrix.inScope]
  let v : ℕ → Ord := fun i => if i = 0 then c else y
  have hv : ∀ i < 2, v i < b := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa [v] using hcb
    · simpa [v] using hy
  have hsat_d : sigma rows (· ≤ 2) false d mat [1] v := by
    simp only [sigma]
    refine ⟨fun _ => b, fun _ => hbd, ?_⟩
    simp [mat, Matrix.eval, v, not_le.2 hy, h2cb]
  have hsat_b : sigma rows (· ≤ 2) false b mat [1] v :=
    (((hR.2 1 Nat.one_pos (by decide) b d).mp h1bd).2 [1] (by simp) 2 mat hscope v hv).mpr hsat_d
  simp only [sigma] at hsat_b
  obtain ⟨a, ha, hcond⟩ := hsat_b
  simp only [mat, Matrix.eval, v, not_not, not_le] at hcond
  exact ⟨a 0, ha 0, hcond.1, hcond.2.2⟩

/-! ### 3. `<₁`-predecessor divisibility and `Π₂`-lifted target gaps -/

/-- `PatPos rows k a c e` implies `veblen (k + 1) (val a) ∣ y` for every `y ≤ c` with `rows 1 y c`. -/
theorem patPos_dvd_rowOne_pred (hR : presents (· ≤ 2) false rows) {k : ℕ} {a : VTm} {c e y : Ord}
    (hP : PatPos rows k a c e) (hyc : y ≤ c) (h1yc : rows 1 y c) :
    veblen ((k : Ord) + 1) (val a) ∣ y := by
  have hpos : (0 : Ord) < (k : Ord) + 1 := Order.lt_add_one_iff.2 zero_le
  rw [← opow_veblen_of_pos hpos (val a)]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  obtain ⟨b, hf, s, hβs, z₂, hz₂, hCz₂⟩ := patPos_dominate_at_source hR hP hβ
  have h1cb := rowOne_of_rowTwo hR (ForkPos.rowTwo hf)
  have h1yb : rows 1 y b := presented_row_trans hR (by decide) h1yc h1cb
  have h1cz₂ : rows 1 c z₂ := rowOne_between hR (by decide) hCz₂.le hz₂.le h1cb
  have hΦ : Ex rows (fun w z => ∃ x', w < x' ∧ (Cov rows s x' z ∧ rows 1 x' z)) :=
    Ex.lt.comp ((Cov.ex s).guard (by decide)) (fun _ _ h => h.1.le)
  obtain ⟨z', hz', x', hux', hCx', h1x'⟩ :=
    hΦ.reflect hR h1yb hu ⟨z₂, hz₂, c, hu.trans_le hyc, hCz₂, h1cz₂⟩
  exact ⟨x', hux', hCx'.le.trans_lt hz',
    (opow_dvd_opow ω hβs).trans (rank hR (val s) s rfl x' z' h1x' hCx')⟩

/-- Every `(n + 1)`-fork `ForkPos rows n c b` satisfies `φ(n + 1, 0) ∣ y` for all `y ≤ c` with
`rows 1 y c`. -/
theorem fork_dvd_rowOne_pred (hR : presents (· ≤ 2) false rows) {n : ℕ} {c b y : Ord}
    (hf : ForkPos rows n c b) (hyc : y ≤ c) (h1yc : rows 1 y c) :
    veblen ((n : Ord) + 1) 0 ∣ y :=
  patPos_dvd_rowOne_pred hR (a := .nil)
    ⟨⟨b, hf, le_rfl⟩, rowOne_of_rowTwo hR (ForkPos.rowTwo hf)⟩ hyc h1yc

/-- **`Π₂`-lifted target gap for `(n + 1)`-forks.**
If `ForkPos rows n c b`, then for ANY `b'` with `rows 2 c b'` and ANY `y < b'`,
`y + φ(n + 1, 0) ≤ b'`. -/
theorem fork_target_add_le (hR : presents (· ≤ 2) false rows) {n : ℕ} {c b b' : Ord}
    (hf : ForkPos rows n c b) (h2cb' : rows 2 c b') :
    ∀ y < b', y + veblen ((n : Ord) + 1) 0 ≤ b' := by
  have hpos : (0 : Ord) < (n : Ord) + 1 := Order.lt_add_one_iff.2 zero_le
  have hP : PatPos rows n .nil c b :=
    ⟨⟨b, hf, le_rfl⟩, rowOne_of_rowTwo hR (ForkPos.rowTwo hf)⟩
  rw [← opow_veblen_of_pos hpos 0]
  refine add_opow_le_of_cofinal (isSuccLimit_veblen_of_pos hpos 0) fun β hβ => ?_
  obtain ⟨b₀, hf₀, s, hβs, z₂, hz₂, hCz₂⟩ := patPos_dominate_at_source hR hP hβ
  have h1cb₀ := rowOne_of_rowTwo hR (ForkPos.rowTwo hf₀)
  have h1cz₂ : rows 1 c z₂ := rowOne_between hR (by decide) hCz₂.le hz₂.le h1cb₀
  have hΦ : Ex rows (fun w z => ∃ x', w < x' ∧ (Cov rows s x' z ∧ rows 1 x' z)) :=
    Ex.lt.comp ((Cov.ex s).guard (by decide)) (fun _ _ h => h.1.le)
  have hc_cof : ∀ u < c, ∃ z' < c, ∃ x', u < x' ∧ (Cov rows s x' z' ∧ rows 1 x' z') := fun u hu =>
    hΦ.reflect hR h1cb₀ hu ⟨z₂, hz₂, c, hu, hCz₂, h1cz₂⟩
  have hb'_cof := hΦ.lift hR h2cb' hc_cof
  intro u hu
  obtain ⟨z', hz', x', hux', hCx', h1x'⟩ := hb'_cof u hu
  exact ⟨x', hCx'.le.trans_lt hz', hux',
    (opow_dvd_opow ω hβs).trans (rank hR (val s) s rfl x' z' h1x' hCx')⟩

/-- **Sharp source lower bound for `(n + 1)`-forks (Wilken 2021 §3.1):**
`φ(n + 1, 0) * ω ^ (n + 1) ≤ c`. -/
theorem fork_sharp_source_le (hR : presents (· ≤ 2) false rows) {n : ℕ} {c b : Ord}
    (hf : ForkPos rows n c b) :
    veblen ((n : Ord) + 1) 0 * (ω : Ord) ^ ((n + 1 : ℕ) : Ord) ≤ c :=
  forkPos_mul_opow_le hR hf (fun _ _ hyc h1yc => fork_dvd_rowOne_pred hR hf hyc h1yc)

/-- **Sharp target lower bound for `(n + 1)`-forks (Wilken 2021 §3.1):**
`φ(n + 1, 0) * (ω ^ (n + 1) + (n + 1)) ≤ b`. -/
theorem fork_sharp_target_le (hR : presents (· ≤ 2) false rows) {n : ℕ} {c b : Ord}
    (hf : ForkPos rows n c b) :
    veblen ((n : Ord) + 1) 0 * ((ω : Ord) ^ ((n + 1 : ℕ) : Ord) + ((n + 1 : ℕ) : Ord)) ≤ b := by
  have hc := fork_sharp_source_le hR hf
  have hb := forkPos_target_offset_le (fun b' h2 => fork_target_add_le hR hf h2) hf
  calc veblen ((n : Ord) + 1) 0 * ((ω : Ord) ^ ((n + 1 : ℕ) : Ord) + ((n + 1 : ℕ) : Ord))
      = veblen ((n : Ord) + 1) 0 * (ω : Ord) ^ ((n + 1 : ℕ) : Ord) +
          veblen ((n : Ord) + 1) 0 * ((n + 1 : ℕ) : Ord) := mul_add _ _ _
    _ ≤ c + veblen ((n : Ord) + 1) 0 * ((n + 1 : ℕ) : Ord) := add_le_add hc le_rfl
    _ ≤ b := hb

/-- `PatOmega rows a c e` implies `veblen ω (val a) ∣ y` for every `y ≤ c` with `rows 1 y c`. -/
theorem patOmega_dvd_rowOne_pred (hR : presents (· ≤ 2) false rows) {a : VTm} {c e y : Ord}
    (hP : PatOmega rows a c e) (hyc : y ≤ c) (h1yc : rows 1 y c) :
    veblen ω (val a) ∣ y := by
  rw [← opow_veblen_of_pos omega0_pos (val a)]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  obtain ⟨b, ⟨_, h2⟩, s, hβs, z₂, hz₂, hCz₂⟩ := patOmega_dominate_at_source hR hP hβ
  have h1cb := rowOne_of_rowTwo hR h2
  have h1yb : rows 1 y b := presented_row_trans hR (by decide) h1yc h1cb
  have h1cz₂ : rows 1 c z₂ := rowOne_between hR (by decide) hCz₂.le hz₂.le h1cb
  have hΦ : Ex rows (fun w z => ∃ x', w < x' ∧ (Cov rows s x' z ∧ rows 1 x' z)) :=
    Ex.lt.comp ((Cov.ex s).guard (by decide)) (fun _ _ h => h.1.le)
  obtain ⟨z', hz', x', hux', hCx', h1x'⟩ :=
    hΦ.reflect hR h1yb hu ⟨z₂, hz₂, c, hu.trans_le hyc, hCz₂, h1cz₂⟩
  exact ⟨x', hux', hCx'.le.trans_lt hz',
    (opow_dvd_opow ω hβs).trans (rank hR (val s) s rfl x' z' h1x' hCx')⟩

/-- Every `P₃`-configuration `c <₂ b <₁ d` satisfies `φ(ω, 0) ∣ y` for all `y ≤ c` with `rows 1 y c`. -/
theorem p3_dvd_rowOne_pred (hR : presents (· ≤ 2) false rows) {c b d y : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d)
    (hyc : y ≤ c) (h1yc : rows 1 y c) :
    veblen ω 0 ∣ y := by
  have h1cd : rows 1 c d :=
    presented_row_trans hR (by decide) (rowOne_of_rowTwo hR h2cb) h1bd
  exact patOmega_dvd_rowOne_pred hR (a := .nil)
    ⟨⟨b, ⟨hcb, h2cb⟩, ⟨⟨d, hbd, le_rfl⟩, h1bd⟩⟩, h1cd⟩ hyc h1yc

/-- **`Π₂`-lifted target gap for `P₃`:**
If `c <₂ b <₁ d`, then for ANY `b'` with `rows 2 c b'` and ANY `y < b'`,
`y + φ(ω, 0) ≤ b'`. -/
theorem p3_target_add_le (hR : presents (· ≤ 2) false rows) {c b d b' : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d)
    (h2cb' : rows 2 c b') :
    ∀ y < b', y + veblen ω 0 ≤ b' := by
  have h1cd : rows 1 c d :=
    presented_row_trans hR (by decide) (rowOne_of_rowTwo hR h2cb) h1bd
  have hP : PatOmega rows .nil c d :=
    ⟨⟨b, ⟨hcb, h2cb⟩, ⟨⟨d, hbd, le_rfl⟩, h1bd⟩⟩, h1cd⟩
  rw [← opow_veblen_of_pos omega0_pos 0]
  refine add_opow_le_of_cofinal (isSuccLimit_veblen_of_pos omega0_pos 0) fun β hβ => ?_
  obtain ⟨b₀, ⟨_, h2₀⟩, s, hβs, z₂, hz₂, hCz₂⟩ := patOmega_dominate_at_source hR hP hβ
  have h1cb₀ := rowOne_of_rowTwo hR h2₀
  have h1cz₂ : rows 1 c z₂ := rowOne_between hR (by decide) hCz₂.le hz₂.le h1cb₀
  have hΦ : Ex rows (fun w z => ∃ x', w < x' ∧ (Cov rows s x' z ∧ rows 1 x' z)) :=
    Ex.lt.comp ((Cov.ex s).guard (by decide)) (fun _ _ h => h.1.le)
  have hc_cof : ∀ u < c, ∃ z' < c, ∃ x', u < x' ∧ (Cov rows s x' z' ∧ rows 1 x' z') := fun u hu =>
    hΦ.reflect hR h1cb₀ hu ⟨z₂, hz₂, c, hu, hCz₂, h1cz₂⟩
  have hb'_cof := hΦ.lift hR h2cb' hc_cof
  intro u hu
  obtain ⟨z', hz', x', hux', hCx', h1x'⟩ := hb'_cof u hu
  exact ⟨x', hCx'.le.trans_lt hz', hux',
    (opow_dvd_opow ω hβs).trans (rank hR (val s) s rfl x' z' h1x' hCx')⟩

/-- **Sharp source lower bound for `P₃` (Wilken 2021 §3.1 line 1215):**
`φ(ω, 0) * ω ^ ω ≤ c`. -/
theorem p3_sharp_source_le (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) :
    veblen ω 0 * (ω : Ord) ^ ω ≤ c :=
  mul_opow_omega0_le_of_nat (veblen_pos (o := ω) (a := 0)) fun n => by
    obtain ⟨bn, _, hfn⟩ := exists_forkPos_below hR hcb hbd h2cb h1bd n
    exact forkPos_mul_opow_le hR hfn
      (fun _ _ hyc h1yc => p3_dvd_rowOne_pred hR hcb hbd h2cb h1bd hyc h1yc)

/-- **Sharp middle-point lower bound for `P₃` (Wilken 2021 §3.1 line 1215):**
`φ(ω, 0) * (ω ^ ω + ω) ≤ b`. -/
theorem p3_sharp_mid_le (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) :
    veblen ω 0 * ((ω : Ord) ^ ω + ω) ≤ b := by
  have hc := p3_sharp_source_le hR hcb hbd h2cb h1bd
  have hcb_gap : c + veblen ω 0 * ω ≤ b :=
    add_mul_omega0_le_of_step (P := fun _ => True) hcb trivial (fun y hyb _ => by
      obtain ⟨b', hb'b, hyb', h2cb'⟩ := p3_reflect_rowTwo_below hR hcb hbd h2cb h1bd hyb
      exact ⟨b', hb'b, trivial, p3_target_add_le hR hcb hbd h2cb h1bd h2cb' y hyb'⟩)
  calc veblen ω 0 * ((ω : Ord) ^ ω + ω)
      = veblen ω 0 * (ω : Ord) ^ ω + veblen ω 0 * ω := mul_add _ _ _
    _ ≤ c + veblen ω 0 * ω := add_le_add hc le_rfl
    _ ≤ b := hcb_gap

/-- **Sharp top-point lower bound for `P₃` (Wilken 2021 §3.1 line 1215):**
`φ(ω, 0) * (ω ^ ω + ω) + 1 ≤ d`. -/
theorem p3_sharp_top_le (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) :
    veblen ω 0 * ((ω : Ord) ^ ω + ω) + 1 ≤ d :=
  Order.succ_le_of_lt ((p3_sharp_mid_le hR hcb hbd h2cb h1bd).trans_lt hbd)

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

/-- Source lower bound for `G₀`: `Γ₀ * ω ^ ω ≤ c`. -/
theorem g0_sharp_source_le (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) * (ω : Ord) ^ ω ≤ c :=
  mul_opow_omega0_le_of_nat isSuccLimit_gamma0.bot_lt fun n => by
    obtain ⟨bn, _, hfn⟩ := exists_forkPos_below hR hcb hbd h2cb h1bd n
    exact forkPos_mul_opow_le hR hfn
      (fun _ _ hyc h1yc => g0_dvd_rowOne_pred hR hcb hbd h2cb h1bd h2cd hyc h1yc)

/-- Middle-point lower bound for `G₀`: `Γ₀ * (ω ^ ω + ω) ≤ b`. -/
theorem g0_sharp_mid_le (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) * ((ω : Ord) ^ ω + ω) ≤ b := by
  have hc := g0_sharp_source_le hR hcb hbd h2cb h1bd h2cd
  have hcb_gap : c + (Γ₀ : Ord) * ω ≤ b :=
    add_mul_omega0_le_of_step (P := fun _ => True) hcb trivial (fun y hyb _ => by
      obtain ⟨b', hb'b, hyb', h2cb'⟩ := p3_reflect_rowTwo_below hR hcb hbd h2cb h1bd hyb
      exact ⟨b', hb'b, trivial, g0_target_add_le hR hcb hbd h2cb h1bd h2cd h2cb' y hyb'⟩)
  calc (Γ₀ : Ord) * ((ω : Ord) ^ ω + ω)
      = (Γ₀ : Ord) * (ω : Ord) ^ ω + (Γ₀ : Ord) * ω := mul_add _ _ _
    _ ≤ c + (Γ₀ : Ord) * ω := add_le_add hc le_rfl
    _ ≤ b := hcb_gap

/-- Top-point lower bound for `G₀`: `Γ₀ * (ω ^ ω + ω) + Γ₀ ≤ d`. -/
theorem g0_sharp_top_le (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) * ((ω : Ord) ^ ω + ω) + Γ₀ ≤ d := by
  have hb := g0_sharp_mid_le hR hcb hbd h2cb h1bd h2cd
  have hbd_gap := g0_target_add_le hR hcb hbd h2cb h1bd h2cd h2cd b hbd
  exact (add_le_add hb le_rfl).trans hbd_gap

/-! ### 4. Unconditional canonical value landmarks (`Q₂`, `P₃ = D_lim`, `G₀`) -/

/-- `V(Q₂)` as a canonical value in `canonicalRange 2`. -/
noncomputable def q2Canon : canonicalRange 2 :=
  ⟨q2Value, q2Code, q2Code_pattern, rfl⟩

/-- **`φ(2, 0) ≤ ι(V(Q₂))` unconditionally** (Wilken 2021 §3.1 line 1212–1213). -/
theorem veblen_two_zero_le_valueIndex_q2 : veblen 2 0 ≤ valueIndex q2Canon := by
  have hR := RnWilken313.presents_rows
  obtain ⟨f, hf, htop⟩ := q2Value_attained hR
  have hf_fork : ForkPos RnWilken313.rows 1 (f 0) (f 2) :=
    ⟨⟨f 1, ⟨hf.1 (by decide : (0 : Fin 3) < 1), hf.2.1⟩,
      hf.1 (by decide : (1 : Fin 3) < 2)⟩, hf.2.2⟩
  have hq2_lt : q2Value < coreBound := canonical_lt_coreBound q2Canon
  have hf0_lt_q2 : f 0 < q2Value := (hf.1 (by decide : (0 : Fin 3) < 2)).trans_eq htop
  have hf0_lt : f 0 < coreBound := hf0_lt_q2.trans hq2_lt
  have h2eq : ((1 : ℕ) : Ord) + 1 = (2 : Ord) := by norm_num
  calc veblen 2 0 = veblen (((1 : ℕ) : Ord) + 1) 0 := by rw [h2eq]
    _ ≤ idxBelow (f 0) := fork_le_idxBelow hR hf0_lt hf_fork
    _ ≤ idxBelow q2Canon.1 := idxBelow_mono hf0_lt_q2.le
    _ = valueIndex q2Canon := idxBelow_canonical q2Canon

/-- **`φ(2, 0) · (ω² + 2) ≤ V(Q₂)` unconditionally** (Wilken 2021 §3.1 line 1212–1213). -/
theorem q2_sharp_lower_bound :
    veblen 2 0 * ((ω : Ord) ^ (2 : Ord) + 2) ≤ q2Value := by
  have hR := RnWilken313.presents_rows
  obtain ⟨f, hf, htop⟩ := q2Value_attained hR
  have hf_fork : ForkPos RnWilken313.rows 1 (f 0) (f 2) :=
    ⟨⟨f 1, ⟨hf.1 (by decide : (0 : Fin 3) < 1), hf.2.1⟩,
      hf.1 (by decide : (1 : Fin 3) < 2)⟩, hf.2.2⟩
  have h2eq : ((1 : ℕ) : Ord) + 1 = (2 : Ord) := by norm_num
  have hcast : ((1 + 1 : ℕ) : Ord) = (2 : Ord) := by norm_num
  have hbound := fork_sharp_target_le hR hf_fork
  rw [h2eq, hcast] at hbound
  exact hbound.trans_eq htop

/-- **`φ(ω, 0) · (ω^ω + ω) + 1 ≤ V(P₃)` unconditionally** (Wilken 2021 §3.1 line 1215). -/
theorem p3_sharp_lower_bound :
    veblen ω 0 * ((ω : Ord) ^ ω + ω) + 1 ≤ p3Value := by
  have hR := RnWilken313.presents_rows
  obtain ⟨f, hf, htop⟩ := p3Value_attained hR
  exact (p3_sharp_top_le hR
    (hf.1 (by decide : (0 : Fin 3) < 1))
    (hf.1 (by decide : (1 : Fin 3) < 2))
    hf.2.1 hf.2.2).trans_eq htop

/-- **`φ(ω, 0) · (ω^ω + ω) + 1 ≤ V(D_lim)` unconditionally.** -/
theorem dlim_sharp_lower_bound :
    veblen ω 0 * ((ω : Ord) ^ ω + ω) + 1 ≤ dlimValue := by
  rw [← p3Value_eq_dlimValue RnWilken313.presents_rows]
  exact p3_sharp_lower_bound

/-- **`Γ₀ · (ω^ω + ω) + Γ₀ ≤ V(G₀)` unconditionally.** -/
theorem g0_sharp_lower_bound :
    (Γ₀ : Ord) * ((ω : Ord) ^ ω + ω) + Γ₀ ≤ g0Value := by
  obtain ⟨c, b, d, hcb, hbd, hd, h2cb, h1bd, h2cd⟩ :=
    exists_g0_of_g0Value RnWilken313.presents_rows
  exact (g0_sharp_top_le RnWilken313.presents_rows hcb hbd h2cb h1bd h2cd).trans hd

/-! ### 5. `R1Calculator` (`by decide`) verification of `< ε₀` shadows -/

section R1ShadowChecks

open R1Calculator

private def nOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def nTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def nThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def nFour : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def nOmega : ONote := ONote.oadd nOne 1 ONote.zero
private def nOmegaPlus1 : ONote := ONote.oadd nOne 1 nOne
private def nOmegaPlus2 : ONote := ONote.oadd nOne 1 nTwo
private def nOmegaSq : ONote := ONote.oadd nTwo 1 ONote.zero
private def nOmegaSqPlus2 : ONote := ONote.oadd nTwo 1 nTwo
private def nOmegaSqPlus3 : ONote := ONote.oadd nTwo 1 nThree
private def nOmegaCu : ONote := ONote.oadd nThree 1 ONote.zero
private def nOmegaCuPlus3 : ONote := ONote.oadd nThree 1 nThree
private def nOmegaCuPlus4 : ONote := ONote.oadd nThree 1 nFour
private def nOmegaPowOmega : ONote := ONote.oadd nOmega 1 ONote.zero
private def nOmegaPowOmegaPlusOmegaPlus1 : ONote := ONote.oadd nOmega 1 nOmegaPlus1
private def nOmegaPowOmegaPlusOmegaPlus2 : ONote := ONote.oadd nOmega 1 nOmegaPlus2

/-- `<₁`-shadow of `n = 0` (`ε₀ · (ω + 1)`): `endpoint ω = ω + 1`. -/
theorem r1_shadow_fork0 :
    endpoint nOmega = nOmegaPlus1 ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaPlus1, by decide⟩ = true ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaPlus2, by decide⟩ = false := by decide

/-- `<₁`-shadow of `n = 1` / `Q₂` (`φ(2, 0) · (ω² + 2)`): `endpoint (ω²) = ω² + 2`. -/
theorem r1_shadow_q2 :
    endpoint nOmegaSq = nOmegaSqPlus2 ∧
      intervalCheck ⟨nOmegaSq, by decide⟩ ⟨nOmegaSqPlus2, by decide⟩ = true ∧
      intervalCheck ⟨nOmegaSq, by decide⟩ ⟨nOmegaSqPlus3, by decide⟩ = false := by decide

/-- `<₁`-shadow of `n = 2` (`φ(3, 0) · (ω³ + 3)`): `endpoint (ω³) = ω³ + 3`. -/
theorem r1_shadow_fork2 :
    endpoint nOmegaCu = nOmegaCuPlus3 ∧
      intervalCheck ⟨nOmegaCu, by decide⟩ ⟨nOmegaCuPlus3, by decide⟩ = true ∧
      intervalCheck ⟨nOmegaCu, by decide⟩ ⟨nOmegaCuPlus4, by decide⟩ = false := by decide

/-- `<₁`-shadow of `P₃` (`φ(ω, 0) · (ω^ω + ω) + 1`): `endpoint (ω^ω) = ω^ω + ω + 1`. -/
theorem r1_shadow_p3 :
    endpoint nOmegaPowOmega = nOmegaPowOmegaPlusOmegaPlus1 ∧
      intervalCheck ⟨nOmegaPowOmega, by decide⟩ ⟨nOmegaPowOmegaPlusOmegaPlus1, by decide⟩ = true ∧
      intervalCheck ⟨nOmegaPowOmega, by decide⟩ ⟨nOmegaPowOmegaPlusOmegaPlus2, by decide⟩ = false := by
  decide

end R1ShadowChecks

end LogicUnity.CrossRepo.RnSharpWilkenLandmarks

#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.rowTwo_reflect_rowOne_pred
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.forkPos_reflect_below
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.fork_dvd_rowOne_pred
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.fork_target_add_le
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.fork_sharp_source_le
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.fork_sharp_target_le
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.p3_dvd_rowOne_pred
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.p3_target_add_le
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.p3_sharp_source_le
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.p3_sharp_mid_le
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.p3_sharp_top_le
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.g0_dvd_rowOne_pred
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.g0_target_add_le
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.g0_sharp_source_le
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.g0_sharp_mid_le
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.g0_sharp_top_le
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.veblen_two_zero_le_valueIndex_q2
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.q2_sharp_lower_bound
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.p3_sharp_lower_bound
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.dlim_sharp_lower_bound
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.g0_sharp_lower_bound
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.r1_shadow_fork0
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.r1_shadow_q2
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.r1_shadow_fork2
#print axioms LogicUnity.CrossRepo.RnSharpWilkenLandmarks.r1_shadow_p3
