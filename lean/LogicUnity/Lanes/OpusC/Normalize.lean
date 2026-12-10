import LogicUnity.Lanes.OpusC.DeadTrim

/-!
# LogicUnity.Lanes.OpusC.Normalize

Only the first row of `◁` and the last column of `▷` enter a value. Zeroing the other rows
of `◁` (except the bottom row) and the other columns of `▷` (except the first column)
keeps weak orientation, first entries, triangularity, and every rule's top-right entry
(`normMarkers`, `normMarkers_rule`). After it, a state is reachable only through the first
row of `◁` and digit words, co-reachable only through digit words and the last column of
`▷` — so `Reach` / `CoReach` of `DeadTrim` become the meaningful notions.

* `no_strict_of_dead_unequal'` — the reduction of `DeadTrim` with reachability measured in
  the normalized interpretation.
-/

namespace LogicUnity.Lanes.OpusC

open LogicUnity.TrackC Matrix Classical

variable {d : ℕ}

/-- Rows kept in `◁` and columns kept in `▷`. -/
def Kept (i : Fin (d + 1)) : Prop := i = 0 ∨ i = Fin.last d

noncomputable def normMat (I : MatrixInterp d) : Sym → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ
  | .lmark => fun i j => if Kept i then I.mat .lmark i j else 0
  | .rmark => fun i j => if Kept j then I.mat .rmark i j else 0
  | σ => I.mat σ

noncomputable def normMarkers (I : MatrixInterp d) : MatrixInterp d where
  mat := normMat I
  nonneg σ i j := by
    cases σ <;> simp only [normMat] <;> first
      | exact I.nonneg _ i j
      | (split_ifs
         · exact I.nonneg _ i j
         · exact le_refl 0)
  bottom_row σ j := by
    cases σ
    case lmark =>
      show (if Kept (Fin.last d) then I.mat .lmark (Fin.last d) j else 0) = _
      rw [if_pos (show Kept (Fin.last d) from Or.inr rfl)]; exact I.bottom_row _ j
    case rmark =>
      show (if Kept j then I.mat .rmark (Fin.last d) j else 0) = _
      by_cases h : Kept j
      · rw [if_pos h]; exact I.bottom_row _ j
      · have : j ≠ Fin.last d := fun e => h (Or.inr e)
        rw [if_neg h, if_neg this]
    all_goals exact I.bottom_row _ j

theorem norm_left_mul (I : MatrixInterp d) (X : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (i j : Fin (d + 1)) :
    (normMat I .lmark * X) i j = if Kept i then (I.mat .lmark * X) i j else 0 := by
  simp only [normMat, Matrix.mul_apply]
  split_ifs <;> simp

theorem norm_right_mul (I : MatrixInterp d) (X : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (i j : Fin (d + 1)) :
    (X * normMat I .rmark) i j = if Kept j then (X * I.mat .rmark) i j else 0 := by
  simp only [normMat, Matrix.mul_apply]
  split_ifs <;> simp

/-- Every rule side is evaluated as before on the kept rows (`l`-rules) or kept columns
(`R`-rules), and as zero elsewhere — the same condition on both sides. -/
theorem normMarkers_rule (I : MatrixInterp d) (r : Rule) :
    ∃ P : Fin (d + 1) → Fin (d + 1) → Prop,
      (∀ i j, (normMarkers I).eval r.lhs i j = if P i j then I.eval r.lhs i j else 0) ∧
      (∀ i j, (normMarkers I).eval r.rhs i j = if P i j then I.eval r.rhs i j else 0) ∧
      P 0 (Fin.last d) := by
  cases r
  case fR =>
    refine ⟨fun _ j => Kept j, ?_, ?_, Or.inr rfl⟩ <;> intro i j <;>
      simp only [MatrixInterp.eval, Rule.lhs, Rule.rhs, Matrix.mul_one] <;>
      first
        | exact norm_right_mul I _ i j
        | (have h := norm_right_mul I 1 i j; simp only [Matrix.one_mul] at h; exact h)
  case tR =>
    refine ⟨fun _ j => Kept j, ?_, ?_, Or.inr rfl⟩ <;> intro i j <;>
      simp only [MatrixInterp.eval, Rule.lhs, Rule.rhs, Matrix.mul_one] <;>
      first
        | (rw [← norm_right_mul I (I.mat .t) i j]; rfl)
        | (rw [← norm_right_mul I (I.mat .d2) i j]; rfl)
  all_goals first
    | (refine ⟨fun i _ => Kept i, ?_, ?_, Or.inl rfl⟩ <;> intro i j <;>
        simp only [MatrixInterp.eval, Rule.lhs, Rule.rhs, Matrix.mul_one] <;>
        (rw [← norm_left_mul I _ i j]; rfl))
    | (refine ⟨fun _ _ => True, ?_, ?_, trivial⟩ <;> intro i j <;>
        simp only [if_true] <;> rfl)

theorem normMarkers_weak (I : MatrixInterp d) (hw : I.WeaklyOrients) :
    (normMarkers I).WeaklyOrients := by
  intro r i j
  obtain ⟨P, hl, hr, _⟩ := normMarkers_rule I r
  rw [hl, hr]
  split_ifs
  · exact hw r i j
  · exact le_refl 0

theorem normMarkers_strict (I : MatrixInterp d) {r : Rule} (hs : I.StrictlyOrients r) :
    (normMarkers I).StrictlyOrients r := by
  obtain ⟨P, hl, hr, h0⟩ := normMarkers_rule I r
  unfold MatrixInterp.StrictlyOrients
  rw [hl, hr, if_pos h0, if_pos h0]; exact hs

theorem normMarkers_first (I : MatrixInterp d) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (σ : Sym) :
    1 ≤ (normMarkers I).mat σ 0 0 := by
  cases σ <;> simp only [normMarkers, normMat] <;> first
    | exact h00 _
    | (rw [if_pos (show Kept (0 : Fin (d + 1)) from Or.inl rfl)]; exact h00 _)

theorem normMarkers_triangular (I : MatrixInterp d) (hT : I.IsUpperTriangular) :
    (normMarkers I).IsUpperTriangular := by
  intro σ i j hji
  cases σ <;> simp only [normMarkers, normMat] <;> first
    | exact hT _ i j hji
    | (split_ifs
       · exact hT _ i j hji
       · rfl)

theorem normMarkers_digit (I : MatrixInterp d) (σ : Sym) (hσ : σ ≠ .lmark ∧ σ ≠ .rmark) :
    (normMarkers I).mat σ = I.mat σ := by
  cases σ <;> simp_all [normMarkers, normMat]

/-- **Dead unequal states are harmless, normalized.** If no upper triangular interpretation of
dimension `d` with equal diagonals of `f` and `t` has a strict rule, then neither has an
upper triangular one in which every state with `f_i ≠ t_i` is unreachable or not
co-reachable after the markers are normalized. -/
theorem no_strict_of_dead_unequal'
    (hEq : ∀ J : MatrixInterp d, J.IsUpperTriangular → (∀ σ, 1 ≤ J.mat σ 0 0) →
      J.WeaklyOrients → (∀ i, J.mat .t i i = J.mat .f i i) → ∀ r, ¬ J.StrictlyOrients r)
    (I : MatrixInterp d) (hT : I.IsUpperTriangular) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hw : I.WeaklyOrients)
    (hdead : ∀ i, I.mat .t i i ≠ I.mat .f i i →
      ¬ Reach (normMarkers I) i ∨ ¬ CoReach (normMarkers I) i) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have ht : (normMarkers I).mat .t = I.mat .t := normMarkers_digit I .t (by simp)
  have hf : (normMarkers I).mat .f = I.mat .f := normMarkers_digit I .f (by simp)
  refine no_strict_of_dead_unequal hEq (normMarkers I) (normMarkers_triangular I hT)
    (normMarkers_first I h00) (normMarkers_weak I hw) ?_ r (normMarkers_strict I hs)
  intro i hi
  rw [ht, hf] at hi
  exact hdead i hi

end LogicUnity.Lanes.OpusC

#print axioms LogicUnity.Lanes.OpusC.normMarkers_weak
#print axioms LogicUnity.Lanes.OpusC.normMarkers_strict
#print axioms LogicUnity.Lanes.OpusC.no_strict_of_dead_unequal'
