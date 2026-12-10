import LogicUnity.Lanes.AstraC.Tri3

/-! Four comparisons of the same matrix powers force an alternating sign pattern
in the differences. The affine last row removes one state from their recurrence. -/

namespace LogicUnity.Lanes.AstraC

noncomputable section

open LogicUnity.TrackC Matrix

def suffix : ℕ → List Sym
  | 0 => [.t, .rmark]
  | n+1 => .f :: suffix n

def word (n : ℕ) : List Sym := .lmark :: suffix n

def path3to5 : List (Rule × ℕ) := [(.tR, 1), (.l2, 0)]
def path9to5 : List (Rule × ℕ) := [
  (.tR, 3), (.f2, 2), (.fR, 3), (.f1, 1), (.tR, 2), (.l0, 0), (.t2, 1), (.tR, 2),
  (.l2, 0), (.t2, 2), (.tR, 3), (.f2, 1), (.f2, 2), (.fR, 3), (.l1, 0), (.f1, 2),
  (.tR, 3), (.f0, 1), (.f2, 2), (.fR, 3), (.l0, 0), (.t1, 1), (.fR, 2), (.l2, 0)]
def path9to17 : List (Rule × ℕ) := [
  (.tR, 3), (.f2, 2), (.fR, 3), (.f1, 1), (.tR, 2), (.l0, 0), (.t2, 1), (.tR, 2),
  (.l2, 0), (.t2, 2), (.f2, 1), (.l1, 0)]
def path33to17 : List (Rule × ℕ) := [
  (.tR, 5), (.f2, 4), (.fR, 5), (.f1, 3), (.tR, 4), (.f0, 2), (.f0, 1), (.f2, 3),
  (.fR, 4), (.f1, 2), (.tR, 3), (.l0, 0), (.t0, 1), (.t2, 2), (.tR, 3), (.l1, 0),
  (.f2, 2), (.f1, 1), (.f2, 3), (.fR, 4), (.t1, 2), (.fR, 3), (.l0, 0), (.t2, 1),
  (.tR, 2), (.l2, 0), (.t2, 2), (.f2, 1), (.l1, 0)]

theorem four_runs :
    runDerivation path3to5 (word 0) = some (word 1) ∧
    runDerivation path9to5 (word 2) = some (word 1) ∧
    runDerivation path9to17 (word 2) = some (word 3) ∧
    runDerivation path33to17 (word 4) = some (word 3) := by decide

def path33pos : Rule → ℕ
  | .fR => 5 | .tR => 5 | .f0 => 2 | .f1 => 3 | .f2 => 4
  | .t0 => 1 | .t1 => 2 | .t2 => 2 | .l0 | .l1 | .l2 => 0

theorem path33mem (r : Rule) : (r, path33pos r) ∈ path33to17 := by cases r <;> decide

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

def trace3 (F : Mat4) := F 0 0 + F 1 1 + F 2 2

/-- Sum of the principal two-by-two minors of the leading block. -/
def minors3 (F : Mat4) :=
  F 0 0 * F 1 1 - F 0 1 * F 1 0 + (F 0 0 * F 2 2 - F 0 2 * F 2 0) +
  (F 1 1 * F 2 2 - F 1 2 * F 2 1)

/-- Determinant of the leading three-by-three block. -/
def determinant3 (F : Mat4) :=
  F 0 0 * (F 1 1 * F 2 2 - F 1 2 * F 2 1) -
  F 0 1 * (F 1 0 * F 2 2 - F 1 2 * F 2 0) +
  F 0 2 * (F 1 0 * F 2 1 - F 1 1 * F 2 0)

variable (I : MatrixInterp 3)

noncomputable def delta (n : ℕ) (i : Fin 4) : ℝ :=
  I.eval (suffix (n+1)) i 3 - I.eval (suffix n) i 3

theorem delta_bottom (n : ℕ) : delta I n 3 = 0 := by
  have hb (k : ℕ) : I.eval (suffix k) 3 3 = 1 :=
    (I.eval_bottom (suffix k) (Fin.last 3)).trans (if_pos rfl)
  simp only [delta, hb, sub_self]

def advance (F : Mat4) (v : Fin 4 → ℝ) (i : Fin 4) :=
  F i 0 * v 0 + F i 1 * v 1 + F i 2 * v 2

theorem delta_succ (n : ℕ) : delta I (n+1) = advance (I.mat .f) (delta I n) := by
  funext i
  unfold delta
  change (I.mat .f * I.eval (suffix (n+1))) i 3 - (I.mat .f * I.eval (suffix n)) i 3 = _
  have h := delta_bottom I n
  unfold delta at h
  rw [mul_apply_four, mul_apply_four, sub_eq_zero.mp h]
  unfold advance
  ring

/-- The cubic Cayley–Hamilton identity evaluated on a vector, for the first three rows. -/
theorem advance_cubic (F : Mat4) (v : Fin 4 → ℝ) (i : Fin 4) (hi : i ≠ 3) :
    advance F (advance F (advance F v)) i = trace3 F * advance F (advance F v) i -
      minors3 F * advance F v i + determinant3 F * v i := by
  have cases4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases cases4 i with rfl | rfl | rfl | rfl
  all_goals first | exact (hi rfl).elim | (unfold advance trace3 minors3 determinant3; ring)

theorem delta_cubic (n : ℕ) (i : Fin 4) :
    delta I (n+3) i = trace3 (I.mat .f) * delta I (n+2) i -
      minors3 (I.mat .f) * delta I (n+1) i + determinant3 (I.mat .f) * delta I n i := by
  by_cases hi : i = 3
  · subst i
    simp only [delta_bottom, mul_zero, sub_zero, add_zero]
  · rw [delta_succ I (n+2), delta_succ I (n+1), delta_succ I n]
    exact advance_cubic _ _ i hi

noncomputable def gap (n : ℕ) := I.eval (word (n+1)) 0 3 - I.eval (word n) 0 3

theorem gap_sum (n : ℕ) : gap I n = ∑ i, I.mat .lmark 0 i * delta I n i := by
  unfold gap delta
  simp only [word, MatrixInterp.eval, Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]

theorem gap_cubic (n : ℕ) :
    gap I (n+3) = trace3 (I.mat .f) * gap I (n+2) - minors3 (I.mat .f) * gap I (n+1) +
      determinant3 (I.mat .f) * gap I n := by
  simp only [gap_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [delta_cubic I n i]
  ring

/-- Only two coefficient signs of the f matrix are required. The other six symbols
and the shape of the f matrix are unrestricted. -/
theorem dim3_no_strict_of_f_coefficients (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hw : I.WeaklyOrients) (hm : 0 ≤ minors3 (I.mat .f))
    (hd : 0 ≤ determinant3 (I.mat .f)) : ∀ r, ¬ I.StrictlyOrients r := by
  obtain ⟨h01, h21, h23, h43⟩ := four_runs
  apply no_strict_of_cert I hw h00 path33to17 (word 4) (word 3) h43 path33pos path33mem
  have h0 : gap I 0 ≤ 0 := sub_nonpos.mpr
    (I.rewrites_matGE hw (runDerivation_sound _ _ _ h01) 0 3)
  have h1 : 0 ≤ gap I 1 := sub_nonneg.mpr
    (I.rewrites_matGE hw (runDerivation_sound _ _ _ h21) 0 3)
  have h2 : gap I 2 ≤ 0 := sub_nonpos.mpr
    (I.rewrites_matGE hw (runDerivation_sound _ _ _ h23) 0 3)
  have ht : 0 ≤ trace3 (I.mat .f) :=
    add_nonneg (add_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _)) (I.nonneg _ _ _)
  have h3 : gap I 3 ≤ 0 := by
    rw [gap_cubic I 0]
    exact add_nonpos (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos ht h2).trans
      (mul_nonneg hm h1))) (mul_nonpos_of_nonneg_of_nonpos hd h0)
  exact sub_nonpos.mp h3

/-- Only the leading three-by-three block of f needs to be upper triangular. -/
theorem dim3_f_upper_triangular (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (h10 : I.mat .f 1 0 = 0) (h20 : I.mat .f 2 0 = 0) (h21 : I.mat .f 2 1 = 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply dim3_no_strict_of_f_coefficients I h00 hw
  · simp only [minors3, h10, h20, h21, mul_zero, sub_zero]
    exact add_nonneg (add_nonneg (mul_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _))
      (mul_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _))) (mul_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _))
  · simp only [determinant3, h10, h20, h21, mul_zero, zero_mul, sub_zero, sub_self, add_zero]
    exact mul_nonneg (I.nonneg _ _ _) (mul_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _))

theorem dim3_upper_triangular_real (ht : I.IsUpperTriangular) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hw : I.WeaklyOrients) : ∀ r, ¬ I.StrictlyOrients r :=
  dim3_f_upper_triangular I h00 hw (ht .f 1 0 (by decide)) (ht .f 2 0 (by decide))
    (ht .f 2 1 (by decide))

end
end LogicUnity.Lanes.AstraC

#print axioms LogicUnity.Lanes.AstraC.four_runs
#print axioms LogicUnity.Lanes.AstraC.path33mem
#print axioms LogicUnity.Lanes.AstraC.gap_cubic
#print axioms LogicUnity.Lanes.AstraC.dim3_no_strict_of_f_coefficients
#print axioms LogicUnity.Lanes.AstraC.dim3_f_upper_triangular
#print axioms LogicUnity.Lanes.AstraC.dim3_upper_triangular_real
