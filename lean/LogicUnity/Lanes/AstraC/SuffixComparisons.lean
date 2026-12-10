import LogicUnity.Lanes.AstraC.OrbitRecurrence
import LogicUnity.Lanes.AstraC.BinaryPaths

namespace LogicUnity.Lanes.AstraC

open LogicUnity.TrackC Matrix

variable (I : MatrixInterp 3) (x y : List Sym)

noncomputable def diffColumn (k : ℕ) (i : Fin 4) :=
  I.eval (repeatF k x) i 3 - I.eval (repeatF k y) i 3

private theorem diff_bottom (k : ℕ) : diffColumn I x y k 3 = 0 := by
  have hb (w : List Sym) : I.eval w 3 3 = 1 := (I.eval_bottom w (Fin.last 3)).trans (if_pos rfl)
  simp only [diffColumn, hb, sub_self]

private theorem diff_succ (k : ℕ) :
    diffColumn I x y (k+1) = advance (I.mat .f) (diffColumn I x y k) := by
  funext i
  have hb := diff_bottom I x y k
  unfold diffColumn at hb ⊢
  change (I.mat .f * I.eval (repeatF k x)) i 3 - (I.mat .f * I.eval (repeatF k y)) i 3 = _
  rw [mul_apply_four, mul_apply_four, sub_eq_zero.mp hb]
  unfold advance
  ring

noncomputable def difference (k : ℕ) :=
  I.eval (frame k x) 0 3 - I.eval (frame k y) 0 3

theorem difference_cubic (k : ℕ) :
    difference I x y (k+3) = trace3 (I.mat .f) * difference I x y (k+2) -
      minors3 (I.mat .f) * difference I x y (k+1) + determinant3 (I.mat .f) * difference I x y k := by
  have hsum (j : ℕ) :
      difference I x y j = ∑ i, I.mat .lmark 0 i * diffColumn I x y j i := by
    simp only [difference, frame, MatrixInterp.eval, Matrix.mul_apply, diffColumn, mul_sub,
      Finset.sum_sub_distrib]
  simp only [hsum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hrec : diffColumn I x y (k+3) i = trace3 (I.mat .f) * diffColumn I x y (k+2) i -
      minors3 (I.mat .f) * diffColumn I x y (k+1) i + determinant3 (I.mat .f) * diffColumn I x y k i := by
    by_cases hi : i = 3
    · subst i
      simp only [diff_bottom, mul_zero, sub_zero, add_zero]
    · rw [diff_succ I x y (k+2), diff_succ I x y (k+1), diff_succ I x y k]
      exact advance_cubic _ _ i hi
  rw [hrec]
  ring

private theorem weak_path (hw : I.WeaklyOrients) {p : List (Rule × ℕ)} {s t : List Sym}
    (h : runDerivation p s = some t) : I.eval t 0 3 ≤ I.eval s 0 3 :=
  I.rewrites_matGE hw (runDerivation_sound _ _ _ h) 0 3

private theorem trace_nonneg : 0 ≤ trace3 (I.mat .f) :=
  add_nonneg (add_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _)) (I.nonneg _ _ _)

/-- The sum of principal minors alone suffices, irrespective of the determinant. -/
theorem dim3_no_strict_of_minors (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hm : 0 ≤ minors3 (I.mat .f)) : ∀ r, ¬ I.StrictlyOrients r := by
  by_cases hd : 0 ≤ determinant3 (I.mat .f)
  · exact dim3_no_strict_of_f_coefficients I h00 hw hm hd
  apply no_strict_of_cert I hw h00 pathA3 _ _ runA3 posA memA
  have h0 : 0 ≤ difference I xA yA 0 := sub_nonneg.mpr (weak_path I hw runA0)
  have h1 : 0 ≤ difference I xA yA 1 := sub_nonneg.mpr (weak_path I hw runA1)
  have h2 : difference I xA yA 2 ≤ 0 := sub_nonpos.mpr (weak_path I hw runA2)
  have h3 : difference I xA yA 3 ≤ 0 := by
    rw [difference_cubic I xA yA 0]
    exact add_nonpos (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (trace_nonneg I) h2).trans
      (mul_nonneg hm h1))) (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) h0)
  exact sub_nonpos.mp h3

/-- Nonnegative determinant alone suffices, irrespective of the principal minors. -/
theorem dim3_no_strict_of_determinant (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hd : 0 ≤ determinant3 (I.mat .f)) : ∀ r, ¬ I.StrictlyOrients r := by
  by_cases hm : 0 ≤ minors3 (I.mat .f)
  · exact dim3_no_strict_of_f_coefficients I h00 hw hm hd
  apply no_strict_of_cert I hw h00 pathB3 _ _ runB3 posB memB
  have h0 : difference I xB yB 0 ≤ 0 := sub_nonpos.mpr (weak_path I hw runB0)
  have h1 : difference I xB yB 1 ≤ 0 := sub_nonpos.mpr (weak_path I hw runB1)
  have h2 : difference I xB yB 2 ≤ 0 := sub_nonpos.mpr (weak_path I hw runB2)
  have h3 : difference I xB yB 3 ≤ 0 := by
    rw [difference_cubic I xB yB 0]
    exact add_nonpos (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (trace_nonneg I) h2).trans
      (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hm) h1))) (mul_nonpos_of_nonneg_of_nonpos hd h0)
  exact sub_nonpos.mp h3

theorem dim3_strict_residual (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    {r : Rule} (hs : I.StrictlyOrients r) :
    minors3 (I.mat .f) < 0 ∧ determinant3 (I.mat .f) < 0 :=
  ⟨lt_of_not_ge (fun hm => dim3_no_strict_of_minors I h00 hw hm r hs),
   lt_of_not_ge (fun hd => dim3_no_strict_of_determinant I h00 hw hd r hs)⟩

end LogicUnity.Lanes.AstraC

#print axioms LogicUnity.Lanes.AstraC.difference_cubic
#print axioms LogicUnity.Lanes.AstraC.dim3_no_strict_of_minors
#print axioms LogicUnity.Lanes.AstraC.dim3_no_strict_of_determinant
#print axioms LogicUnity.Lanes.AstraC.dim3_strict_residual
