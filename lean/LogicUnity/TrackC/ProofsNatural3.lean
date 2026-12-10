import LogicUnity.TrackC.ProofsReal

/-!
# LogicUnity.TrackC.ProofsNatural3

Theorem N in dimension 3 (LU-C-T7, notes C-R07): no matrix interpretation of dimension 3
with natural-number entries and first diagonal entries at least 1 orients all rules of `𝒯`
weakly and any rule strictly.

The pumping step is `A⁴ ≥ A²` for a homogenized 4×4 natural matrix `A` with first entry at
least 1 (`sq_sq_ge_sq_dim3`), proved by cases on which of the two middle diagonal entries
of `A²` vanish.  The certificate is `cert31 : ◁t1²▷ →⁺ ◁t1⁴▷` (31 reaches 283).
-/

namespace LogicUnity.TrackC

open Matrix

theorem mul_apply_four (A B : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]

theorem entry_mul_le {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : ∀ i j, 0 ≤ X i j)
    (hY : ∀ i j, 0 ≤ Y i j) (i k j : Fin n) : X i k * Y k j ≤ (X * Y) i j := by
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun m => X i m * Y m j)
    (fun m _ => mul_nonneg (hX i m) (hY m j)) (Finset.mem_univ k)

theorem mid_cases : ∀ i j : Fin 4, i ≠ 3 → j ≠ 3 → i ≠ 0 → j ≠ 0 →
    (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) := by
  decide

/-- `A⁴ ≥ A²` for a 4×4 natural matrix with first entry at least 1 and last row
`(0,0,0,1)`. -/
theorem sq_sq_ge_sq_dim3 {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hnat : ∀ i j, ∃ k : ℕ, A i j = (k : ℝ)) (h00 : 1 ≤ A 0 0)
    (hbot : ∀ j, A 3 j = if j = 3 then 1 else 0) : MatGE ((A * A) * (A * A)) (A * A) := by
  have hA : ∀ i j, 0 ≤ A i j := fun i j => by
    obtain ⟨k, hk⟩ := hnat i j; rw [hk]; exact Nat.cast_nonneg k
  set X := A * A with hXdef
  have hX : ∀ i j, 0 ≤ X i j := fun i j => by
    rw [hXdef, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hA k j)
  have hXnat : ∀ i j, ∃ k : ℕ, X i j = (k : ℝ) := natural_mul hnat hnat
  have hA30 : A 3 0 = 0 := by have := hbot 0; rwa [if_neg (by decide)] at this
  have hA31 : A 3 1 = 0 := by have := hbot 1; rwa [if_neg (by decide)] at this
  have hA32 : A 3 2 = 0 := by have := hbot 2; rwa [if_neg (by decide)] at this
  have hA33 : A 3 3 = 1 := by have := hbot 3; rwa [if_pos rfl] at this
  have hX3 : ∀ j, X 3 j = A 3 j := fun j => by
    rw [hXdef, mul_apply_four, hA30, hA31, hA32, hA33]; ring
  have hX00 : 1 ≤ X 0 0 := by
    have h1 := entry_mul_le hA hA 0 0 0
    have h2 : (1 : ℝ) ≤ A 0 0 * A 0 0 := by nlinarith
    exact h2.trans h1
  have dich : ∀ i, X i i = 0 ∨ 1 ≤ X i i := fun i => by
    obtain ⟨k, hk⟩ := hXnat i i
    rcases Nat.eq_zero_or_pos k with h | h
    · left; rw [hk, h]; simp
    · right; rw [hk]; exact_mod_cast h
  -- the off-diagonal case, for the two middle states
  have off12 : X 1 1 = 0 → X 2 2 = 0 → X 1 2 ≤ (X * X) 1 2 := by
    intro h11 h22
    have e11 : X 1 1 = A 1 0 * A 0 1 + A 1 1 * A 1 1 + A 1 2 * A 2 1 + A 1 3 * A 3 1 :=
      mul_apply_four A A 1 1
    have e22 : X 2 2 = A 2 0 * A 0 2 + A 2 1 * A 1 2 + A 2 2 * A 2 2 + A 2 3 * A 3 2 :=
      mul_apply_four A A 2 2
    have a11 : A 1 1 = 0 := by
      have : A 1 1 * A 1 1 ≤ 0 := by
        nlinarith [mul_nonneg (hA 1 0) (hA 0 1), mul_nonneg (hA 1 2) (hA 2 1),
          mul_nonneg (hA 1 3) (hA 3 1)]
      nlinarith [hA 1 1]
    have a22 : A 2 2 = 0 := by
      have : A 2 2 * A 2 2 ≤ 0 := by
        nlinarith [mul_nonneg (hA 2 0) (hA 0 2), mul_nonneg (hA 2 1) (hA 1 2),
          mul_nonneg (hA 2 3) (hA 3 2)]
      nlinarith [hA 2 2]
    have e12 : X 1 2 = A 1 0 * A 0 2 := by
      rw [hXdef, mul_apply_four, a11, a22, hA32]; ring
    have h10 : A 1 0 ≤ X 1 0 := by
      have := entry_mul_le hA hA 1 0 0
      nlinarith [hA 1 0]
    have h02 : A 0 2 ≤ X 0 2 := by
      have := entry_mul_le hA hA 0 0 2
      nlinarith [hA 0 2]
    have := entry_mul_le hX hX 1 0 2
    rw [e12]
    nlinarith [hA 1 0, hA 0 2, hX 1 0, hX 0 2, mul_le_mul h10 h02 (hA 0 2) (hX 1 0)]
  have off21 : X 1 1 = 0 → X 2 2 = 0 → X 2 1 ≤ (X * X) 2 1 := by
    intro h11 h22
    have e11 : X 1 1 = A 1 0 * A 0 1 + A 1 1 * A 1 1 + A 1 2 * A 2 1 + A 1 3 * A 3 1 :=
      mul_apply_four A A 1 1
    have e22 : X 2 2 = A 2 0 * A 0 2 + A 2 1 * A 1 2 + A 2 2 * A 2 2 + A 2 3 * A 3 2 :=
      mul_apply_four A A 2 2
    have a11 : A 1 1 = 0 := by
      have : A 1 1 * A 1 1 ≤ 0 := by
        nlinarith [mul_nonneg (hA 1 0) (hA 0 1), mul_nonneg (hA 1 2) (hA 2 1),
          mul_nonneg (hA 1 3) (hA 3 1)]
      nlinarith [hA 1 1]
    have a22 : A 2 2 = 0 := by
      have : A 2 2 * A 2 2 ≤ 0 := by
        nlinarith [mul_nonneg (hA 2 0) (hA 0 2), mul_nonneg (hA 2 1) (hA 1 2),
          mul_nonneg (hA 2 3) (hA 3 2)]
      nlinarith [hA 2 2]
    have e21 : X 2 1 = A 2 0 * A 0 1 := by
      rw [hXdef, mul_apply_four, a11, a22, hA31]; ring
    have h20 : A 2 0 ≤ X 2 0 := by
      have := entry_mul_le hA hA 2 0 0
      nlinarith [hA 2 0]
    have h01 : A 0 1 ≤ X 0 1 := by
      have := entry_mul_le hA hA 0 0 1
      nlinarith [hA 0 1]
    have := entry_mul_le hX hX 2 0 1
    rw [e21]
    nlinarith [hA 2 0, hA 0 1, hX 2 0, hX 0 1, mul_le_mul h20 h01 (hA 0 1) (hX 2 0)]
  intro i j
  by_cases hi3 : i = 3
  · subst hi3
    rw [mul_apply_four, hX3 0, hX3 1, hX3 2, hX3 3, hA30, hA31, hA32, hA33]
    simp
  by_cases hj3 : j = 3
  · subst hj3
    have := entry_mul_le hX hX i 3 3
    rw [hX3 3, hA33, mul_one] at this
    exact this
  by_cases hi0 : i = 0
  · subst hi0
    have := entry_mul_le hX hX 0 0 j
    nlinarith [hX 0 j]
  by_cases hj0 : j = 0
  · subst hj0
    have := entry_mul_le hX hX i 0 0
    nlinarith [hX i 0]
  rcases dich i with hii | hii
  · rcases dich j with hjj | hjj
    · -- both middle diagonal entries of X vanish
      rcases mid_cases i j hi3 hj3 hi0 hj0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hii]; exact (mul_nonneg (hX 1 0) (hX 0 1)).trans (entry_mul_le hX hX 1 0 1)
      · exact off12 hii hjj
      · exact off21 hjj hii
      · rw [hii]; exact (mul_nonneg (hX 2 0) (hX 0 2)).trans (entry_mul_le hX hX 2 0 2)
    · have := entry_mul_le hX hX i j j
      nlinarith [hX i j]
  · have := entry_mul_le hX hX i i j
    nlinarith [hX i j]

/-- **Theorem N in dimension 3**: natural entries, no assumption on shape. -/
theorem dim3_natural (I : MatrixInterp 3) (hnat : I.IsNatural) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hw : I.WeaklyOrients) : ∀ r : Rule, ¬ I.StrictlyOrients r := by
  apply no_strict_of_cert I hw h00 cert31 s31 e283 cert31_runs cert31Pos cert31_mem
  have hblock : MatGE ((I.mat .d1 * I.mat .d1) * (I.mat .d1 * I.mat .d1)) (I.mat .d1 * I.mat .d1) :=
    sq_sq_ge_sq_dim3 (hnat .d1) (h00 .d1) (I.bottom_row .d1)
  have e11 : I.eval [.d1, .d1] = I.mat .d1 * I.mat .d1 := eval_cons_cons I .d1 .d1
  have es : I.eval s31 = I.eval [.lmark, .t] * (I.mat .d1 * I.mat .d1) * I.eval [.rmark] := by
    rw [← e11, ← I.eval_append, ← I.eval_append]; rfl
  have ee : I.eval e283 = I.eval [.lmark, .t] *
      ((I.mat .d1 * I.mat .d1) * (I.mat .d1 * I.mat .d1)) * I.eval [.rmark] := by
    rw [← e11, ← I.eval_append, ← I.eval_append, ← I.eval_append]; rfl
  rw [es, ee]
  have hnn : ∀ i j, 0 ≤ (I.mat .d1 * I.mat .d1) i j := fun i j => by
    rw [← e11]; exact I.eval_nonneg _ i j
  exact matGE_mul (matGE_mul (matGE_refl _) hblock (I.eval_nonneg _) (fun i j => by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hnn i k) (hnn k j)))
    (matGE_refl _) (fun i j => by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (I.eval_nonneg _ i k) (hnn k j))
    (I.eval_nonneg _) 0 (Fin.last 3)

end LogicUnity.TrackC

#print axioms LogicUnity.TrackC.sq_sq_ge_sq_dim3
#print axioms LogicUnity.TrackC.dim3_natural
