import LogicUnity.TrackC.ProofsBitMoments4

/-!
# Marked bit degree one

The C-R22 argument, retaining the full homogeneous matrices and both markers.

* `marked_row_bitDegree_one`: if every marked row `L * F^a * (T-F)` is
  supported on the homogeneous last coordinate, every coefficient with two
  or more binary differences vanishes.
* `diagonal_digits_marked_row`: weak orientation and diagonal digit leading
  blocks imply that marked-row condition. The marker blocks and all affine
  columns remain unrestricted.
* `diagonal_digits_no_strict`: the inherited degree-four certificate excludes
  every strict rule, in every dimension, under the standard first-entry bounds.
-/

namespace LogicUnity.Lanes.AstraC4

open Matrix LogicUnity.TrackC

variable {d : ℕ}

/-- The full homogeneous marked row has no leading-coordinate component after
any number of `f` letters and one binary difference. -/
def MarkedRowCondition (I : MatrixInterp d) : Prop :=
  ∀ (a : ℕ) (j : Fin (d + 1)), j ≠ Fin.last d →
    (I.mat .lmark * I.mat .f ^ a * (I.mat .t - I.mat .f)) 0 j = 0

private theorem row_mul_of_support {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : ∀ j, j ≠ Fin.last n → A 0 j = 0) (j : Fin (n + 1)) :
    (A * B) 0 j = A 0 (Fin.last n) * B (Fin.last n) j := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single (Fin.last n)
  · intro k _ hk
    rw [hA k hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem bitTerm_bottom_zero (I : MatrixInterp d) :
    ∀ (m : List Bool), 0 < m.count true →
      ∀ j, bitTerm (I.mat .f) (I.mat .t - I.mat .f) m (Fin.last d) j = 0 := by
  intro m
  induction m with
  | nil => simp
  | cons b m ih =>
    intro hm j
    cases b
    · have hm' : 0 < m.count true := by simpa using hm
      simp only [bitTerm, List.map_cons, Bool.false_eq_true, ↓reduceIte, List.prod_cons]
      rw [Matrix.mul_apply]
      simpa [I.bottom_row, bitTerm] using ih hm' j
    · simp [bitTerm, Matrix.mul_apply, I.bottom_row]

private theorem marked_two_differences (I : MatrixInterp d) (h : MarkedRowCondition I) :
    ∀ (m : List Bool) (a : ℕ), 1 < m.count true →
      ∀ j, (I.mat .lmark * I.mat .f ^ a *
        bitTerm (I.mat .f) (I.mat .t - I.mat .f) m) 0 j = 0 := by
  intro m
  induction m with
  | nil => simp
  | cons b m ih =>
    intro a hm j
    cases b
    · have hm' : 1 < m.count true := by simpa using hm
      simpa only [bitTerm, List.map_cons, Bool.false_eq_true, ↓reduceIte,
        List.prod_cons, pow_succ, Matrix.mul_assoc] using ih (a + 1) hm' j
    · have hm' : 0 < m.count true := by simpa using hm
      have hz : ((I.mat .lmark * I.mat .f ^ a * (I.mat .t - I.mat .f)) *
          bitTerm (I.mat .f) (I.mat .t - I.mat .f) m) 0 j = 0 := by
        rw [row_mul_of_support _ _ (h a) j, bitTerm_bottom_zero I m hm' j, mul_zero]
      simpa only [bitTerm, List.map_cons, ↓reduceIte, List.prod_cons,
        Matrix.mul_assoc] using hz

/-- The one-sided marked-row criterion implies the exact repository predicate
`BitDegree I 1`, without any restriction on affine columns or marker blocks. -/
theorem marked_row_bitDegree_one (I : MatrixInterp d) (h : MarkedRowCondition I) :
    BitDegree I 1 := by
  intro m hm
  have hz : ∀ j, (I.mat .lmark * bitTerm (I.mat .f) (I.mat .t - I.mat .f) m) 0 j = 0 := by
    intro j
    simpa using marked_two_differences I h m 0 hm j
  unfold MatrixInterp.coef
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [hz j, zero_mul]

/-- The five digit leading blocks are diagonal in the original coordinates.
The condition on the homogeneous bottom row is already automatic, while no
condition is imposed on affine columns or on either marker. -/
def DiagonalDigitLeading (I : MatrixInterp d) : Prop :=
  ∀ s ∈ ([.f, .t, .d0, .d1, .d2] : List Sym),
    ∀ (i j : Fin (d + 1)), j ≠ Fin.last d → i ≠ j → I.mat s i j = 0

private theorem mul_diagonal_column {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (hB : ∀ k, k ≠ j → B k j = 0) :
    (A * B) i j = A i j * B j j := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single j
  · intro k _ hk
    rw [hB k hk, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem mul_power_diagonal_column {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (hB : ∀ k, k ≠ j → B k j = 0) (a : ℕ) :
    (A * B ^ a) i j = A i j * (B j j) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ← Matrix.mul_assoc, mul_diagonal_column _ _ _ _ hB, ih, pow_succ]
    ring

private theorem scalar_binary_eq {f t a b : ℝ}
    (hf : 0 ≤ f) (ht : 0 ≤ t)
    (hfb : f * b = a * t) (hta : t * a = b * t)
    (hat : t ≤ a) (hbf : f ^ 2 ≤ b) : f = t := by
  by_cases hf0 : f = 0
  · rw [hf0] at hfb ⊢
    have hsq : t * t ≤ a * t := mul_le_mul_of_nonneg_right hat ht
    nlinarith [sq_nonneg t]
  · have hfp : 0 < f := lt_of_le_of_ne hf (Ne.symm hf0)
    have hbp : 0 < b := (pow_pos hfp 2).trans_le hbf
    have htp : 0 < t := by
      by_contra h
      have ht0 : t = 0 := le_antisymm (le_of_not_gt h) ht
      rw [ht0, mul_zero] at hfb
      exact (mul_ne_zero hfp.ne' hbp.ne') hfb
    have hab : a = b := mul_left_cancel₀ htp.ne' (by
      calc t * a = b * t := hta
           _ = t * b := mul_comm _ _)
    apply mul_right_cancel₀ hbp.ne'
    calc f * b = a * t := hfb
         _ = t * b := by rw [hab, mul_comm]

/-- Every leading coordinate seen directly by the left marker has equal
binary diagonal entries. Only weak orientation is needed. -/
theorem diagonal_visible_binary_eq (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (hd : DiagonalDigitLeading I) (j : Fin (d + 1)) (hj : j ≠ Fin.last d)
    (hl : 0 < I.mat .lmark 0 j) : I.mat .f j j = I.mat .t j j := by
  have col (s : Sym) (hs : s ∈ ([.f, .t, .d0, .d1, .d2] : List Sym))
      (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (i : Fin (d + 1)) :
      (A * I.mat s) i j = A i j * I.mat s j j :=
    mul_diagonal_column A (I.mat s) i j (fun k hk => hd s hs k j hj hk)
  have h1 := hw .f1 j j
  have h2 := hw .f2 j j
  have h3 := hw .t0 j j
  have h4 := hw .t1 j j
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one] at h1 h2 h3 h4
  rw [col .t (by simp), col .d1 (by simp)] at h1
  rw [col .f (by simp), col .d2 (by simp)] at h2
  rw [col .t (by simp), col .d0 (by simp)] at h3
  rw [col .f (by simp), col .d1 (by simp)] at h4
  have hfb : I.mat .f j j * I.mat .d1 j j = I.mat .d0 j j * I.mat .t j j := by
    nlinarith
  have hta : I.mat .t j j * I.mat .d0 j j = I.mat .d1 j j * I.mat .t j j := by
    nlinarith
  have h0 := hw .l0 0 j
  have h1L := hw .l1 0 j
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one] at h0 h1L
  rw [col .t (by simp), col .d0 (by simp)] at h0
  rw [← Matrix.mul_assoc, col .f (by simp), col .f (by simp), col .d1 (by simp)] at h1L
  have hat : I.mat .t j j ≤ I.mat .d0 j j := (mul_le_mul_iff_right₀ hl).mp h0
  have hbf : (I.mat .f j j) ^ 2 ≤ I.mat .d1 j j := by
    apply (mul_le_mul_iff_right₀ hl).mp
    nlinarith
  exact scalar_binary_eq (I.nonneg .f j j) (I.nonneg .t j j) hfb hta hat hbf

/-- Diagonal digit leading blocks force the marked-row condition. -/
theorem diagonal_digits_marked_row (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (hd : DiagonalDigitLeading I) : MarkedRowCondition I := by
  intro a j hj
  have hF : ∀ k, k ≠ j → I.mat .f k j = 0 := fun k hk => hd .f (by simp) k j hj hk
  have hT : ∀ k, k ≠ j → I.mat .t k j = 0 := fun k hk => hd .t (by simp) k j hj hk
  have hE : ∀ k, k ≠ j → (I.mat .t - I.mat .f) k j = 0 := by
    intro k hk
    simp [hT k hk, hF k hk]
  rw [mul_diagonal_column _ _ _ _ hE,
    mul_power_diagonal_column _ _ _ _ hF, Matrix.sub_apply]
  by_cases hl : I.mat .lmark 0 j = 0
  · simp [hl]
  · have hlp : 0 < I.mat .lmark 0 j := lt_of_le_of_ne (I.nonneg .lmark 0 j) (Ne.symm hl)
    rw [diagonal_visible_binary_eq I hw hd j hj hlp]
    simp

/-- Diagonal digit leading blocks have marked bit degree at most one. -/
theorem diagonal_digits_bitDegree_one (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (hd : DiagonalDigitLeading I) : BitDegree I 1 :=
  marked_row_bitDegree_one I (diagonal_digits_marked_row I hw hd)

/-- The marked-row criterion excludes strictness in every dimension, by the
inherited moment certificate. -/
theorem no_strict_of_marked_row (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (h : MarkedRowCondition I) :
    ∀ r : Rule, ¬ I.StrictlyOrients r :=
  Moments4.no_strict_of_bitDegree4 I hw h00 ((marked_row_bitDegree_one I h).mono (by decide))

/-- C-R22: arbitrary nonnegative affine columns and marker blocks are allowed;
only the five digit leading blocks are required to be diagonal. -/
theorem diagonal_digits_no_strict (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (hd : DiagonalDigitLeading I) :
    ∀ r : Rule, ¬ I.StrictlyOrients r :=
  no_strict_of_marked_row I hw h00 (diagonal_digits_marked_row I hw hd)

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.marked_row_bitDegree_one
#print axioms LogicUnity.Lanes.AstraC4.diagonal_visible_binary_eq
#print axioms LogicUnity.Lanes.AstraC4.diagonal_digits_marked_row
#print axioms LogicUnity.Lanes.AstraC4.diagonal_digits_bitDegree_one
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_marked_row
#print axioms LogicUnity.Lanes.AstraC4.diagonal_digits_no_strict
