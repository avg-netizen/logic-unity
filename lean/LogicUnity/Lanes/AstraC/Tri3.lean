import LogicUnity.TrackC.ProofsTrim
import LogicUnity.TrackC.ProofsNatural3

namespace LogicUnity.Lanes.AstraC

open LogicUnity.TrackC Matrix

variable {d : ℕ} (I : MatrixInterp d)

/-- A column inequality for the single digit 1 suffices for the 31-to-283 certificate. -/
theorem no_strict_of_one_column (hw : I.WeaklyOrients) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hc : ∀ i, I.mat .rmark i (Fin.last d) ≤ (I.mat .d1 * I.mat .rmark) i (Fin.last d)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  let v := Fin.last d
  have hstep (P : List Sym) :
      I.eval (P ++ [.rmark]) 0 v ≤ I.eval (P ++ [.d1, .rmark]) 0 v := by
    simp only [I.eval_append, MatrixInterp.eval, Matrix.mul_one]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hc k) (I.eval_nonneg P 0 k)
  apply no_strict_of_cert I hw h00 cert31 s31 e283 cert31_runs cert31Pos cert31_mem
  exact (hstep [.lmark, .t, .d1, .d1]).trans (hstep [.lmark, .t, .d1, .d1, .d1])

theorem erase_one : Rewrites [.lmark, .d1, .rmark] [.lmark, .rmark] :=
  Rewrites.step (r := .l1) ⟨[], [.rmark], rfl, rfl⟩
    (Rewrites.step (r := .fR) ⟨[.lmark, .f], [], rfl, rfl⟩
      (Rewrites.step (r := .fR) ⟨[.lmark], [], rfl, rfl⟩ (Rewrites.refl _)))

/-- Every row of the left marker sees a nonnegative increment when 1 precedes the right marker. -/
theorem left_one_column (hw : I.WeaklyOrients) (i : Fin (d+1)) :
    (I.mat .lmark * I.mat .rmark) i (Fin.last d) ≤
      (I.mat .lmark * (I.mat .d1 * I.mat .rmark)) i (Fin.last d) := by
  simpa [MatrixInterp.eval] using I.rewrites_matGE hw erase_one i (Fin.last d)

section
variable (J : MatrixInterp 3)

/-- Row 2 of the marker isolates the last intermediate state. -/
theorem one_column_last_middle (ht : J.IsUpperTriangular) (hw : J.WeaklyOrients)
    (hL : 0 < J.mat .lmark 2 2) :
    J.mat .rmark 2 3 ≤ (J.mat .d1 * J.mat .rmark) 2 3 := by
  have h := left_one_column J hw 2
  change _ ≤ (J.mat .lmark * (J.mat .d1 * J.mat .rmark)) 2 3 at h
  have hb : (J.mat .d1 * J.mat .rmark) 3 3 = J.mat .rmark 3 3 := by
    rw [mul_apply_four]
    simp only [ht .d1 3 0 (by decide), ht .d1 3 1 (by decide), ht .d1 3 2 (by decide),
      show J.mat .d1 3 3 = 1 from (J.bottom_row .d1 (Fin.last 3)).trans (if_pos rfl)]
    ring
  change (J.mat .lmark * J.mat .rmark) 2 3 ≤ _ at h
  rw [mul_apply_four, mul_apply_four (J.mat .lmark) (J.mat .d1 * J.mat .rmark),
    ht .lmark 2 0 (by decide), ht .lmark 2 1 (by decide), hb] at h
  exact le_of_mul_le_mul_left (by linarith : J.mat .lmark 2 2 * J.mat .rmark 2 3 ≤
    J.mat .lmark 2 2 * (J.mat .d1 * J.mat .rmark) 2 3) hL

/-- The exceptional sign pattern with positive marker diagonals is a loss at
state 1 paid for by a strict gain at state 2 through the marker entry (1,2). -/
theorem positive_marker_residual (ht : J.IsUpperTriangular) (hw : J.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ J.mat σ 0 0)
    (hL1 : 0 < J.mat .lmark 1 1) (hL2 : 0 < J.mat .lmark 2 2)
    {r : Rule} (hs : J.StrictlyOrients r) :
    (J.mat .d1 * J.mat .rmark) 1 3 < J.mat .rmark 1 3 ∧
    J.mat .rmark 2 3 < (J.mat .d1 * J.mat .rmark) 2 3 ∧ 0 < J.mat .lmark 1 2 := by
  let W := J.mat .d1 * J.mat .rmark
  have h3 : W 3 3 = J.mat .rmark 3 3 := by
    dsimp [W]
    rw [mul_apply_four]
    simp only [ht .d1 3 0 (by decide), ht .d1 3 1 (by decide), ht .d1 3 2 (by decide),
      show J.mat .d1 3 3 = 1 from (J.bottom_row .d1 (Fin.last 3)).trans (if_pos rfl)]
    ring
  have h1 : W 1 3 < J.mat .rmark 1 3 := by
    by_contra! hn
    apply no_strict_of_one_column J hw h00 _ r hs
    intro j
    fin_cases j
    · exact first_entry_mul_ge (J.nonneg .d1) (J.nonneg .rmark) (h00 .d1) 3
    · exact hn
    · exact one_column_last_middle J ht hw hL2
    · exact h3.ge
  have h := left_one_column J hw 1
  change (J.mat .lmark * J.mat .rmark) 1 3 ≤ (J.mat .lmark * W) 1 3 at h
  rw [mul_apply_four, mul_apply_four (J.mat .lmark) W, ht .lmark 1 0 (by decide), h3] at h
  have hp : 0 < J.mat .lmark 1 2 * (W 2 3 - J.mat .rmark 2 3) := by
    linarith [mul_lt_mul_of_pos_left h1 hL1]
  rcases (mul_pos_iff.mp hp) with ⟨hl, hd⟩ | ⟨hl, _⟩
  · exact ⟨h1, sub_pos.mp hd, hl⟩
  · exact (not_lt_of_ge (J.nonneg .lmark 1 2) hl).elim

theorem no_strict_of_diagonal_marker_block (ht : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (h00 : ∀ σ, 1 ≤ J.mat σ 0 0)
    (hL1 : 0 < J.mat .lmark 1 1) (hL2 : 0 < J.mat .lmark 2 2)
    (h12 : J.mat .lmark 1 2 = 0) : ∀ r, ¬ J.StrictlyOrients r := by
  intro r hs
  have h := (positive_marker_residual J ht hw h00 hL1 hL2 hs).2.2
  linarith

end
end LogicUnity.Lanes.AstraC

#print axioms LogicUnity.Lanes.AstraC.no_strict_of_one_column
#print axioms LogicUnity.Lanes.AstraC.one_column_last_middle
#print axioms LogicUnity.Lanes.AstraC.positive_marker_residual
#print axioms LogicUnity.Lanes.AstraC.no_strict_of_diagonal_marker_block
