import LogicUnity.Lanes.OpusC.Diagonal

/-!
# LogicUnity.Lanes.FableC1.Characters

LU-C-L6 (*Characters*, C-R09), which was proved by hand and marked "Not yet in Lean".

Setting: an upper triangular, weakly orienting real interpretation of any dimension, one
state `i`; `f_i, t_i, 0_i, 1_i, 2_i, ◁_i, ▷_i` are the diagonal entries at `i`.

* `character_of_pos` — if `f_i, t_i, 1_i > 0` then `f_i = t_i` and `0_i = 1_i = 2_i`.
  (Three positivity hypotheses suffice; LU-C-L6 assumed all five.)
* `character_L6` — LU-C-L6, digit part, as stated in `CONJECTURES.md`.
* `marker_diag_ineqs` — the five marker rules on the diagonal.
* `diag_one_of_markers_pos` — if `◁_i > 0` and `▷_i > 0` then all five digit diagonal
  entries at `i` equal `1`. No positivity of the digit entries is assumed: it follows.
  This contains the marker part of LU-C-L6 (`β = δ = 1`) and removes its hypothesis.
* `character_L6_markers` — LU-C-L6, marker part, as stated.
-/

namespace LogicUnity.Lanes.FableC1

open LogicUnity.TrackC LogicUnity.Lanes.OpusC Matrix

variable {d : ℕ}

/-! ### Real-arithmetic cores -/

/-- The digit equalities on the diagonal force a character once `f, t, 1` are positive. -/
theorem character_core (f t z o w : ℝ) (hf : 0 < f) (ht : 0 < t) (ho : 0 < o)
    (e1 : f * o = z * t) (e2 : f * w = o * f) (e3 : t * z = o * t) :
    f = t ∧ z = o ∧ w = o := by
  have hw : w = o := by
    have h : f * w = f * o := by rw [e2]; ring
    exact mul_left_cancel₀ hf.ne' h
  have hz : z = o := by
    have h : t * z = t * o := by rw [e3]; ring
    exact mul_left_cancel₀ ht.ne' h
  have hft : f = t := by
    have h : o * f = o * t := by
      calc o * f = f * o := by ring
        _ = z * t := e1
        _ = o * t := by rw [hz]
    exact mul_left_cancel₀ ho.ne' h
  exact ⟨hft, hz, hw⟩

/-- With both marker entries positive, the digit equalities and the five marker
inequalities force all five digit entries to be `1`. -/
theorem markers_core (f t z o w l r : ℝ) (nf : 0 ≤ f) (nt : 0 ≤ t) (nw : 0 ≤ w)
    (hl : 0 < l) (hr : 0 < r)
    (e1 : f * o = z * t) (e2 : f * w = o * f) (e3 : t * z = o * t)
    (m1 : r ≤ f * r) (m2 : w * r ≤ t * r) (m4 : l * (f * f) ≤ l * o)
    (m5 : l * (f * t) ≤ l * w) :
    f = 1 ∧ t = 1 ∧ z = 1 ∧ o = 1 ∧ w = 1 := by
  have f1 : 1 ≤ f := by
    by_contra h
    push_neg at h
    have := mul_lt_mul_of_pos_right h hr
    linarith
  have wt : w ≤ t := le_of_mul_le_mul_right m2 hr
  have ffo : f * f ≤ o := le_of_mul_le_mul_left m4 hl
  have ftw : f * t ≤ w := le_of_mul_le_mul_left m5 hl
  have o1 : 1 ≤ o := by
    have : (1 : ℝ) * 1 ≤ f * f := mul_le_mul f1 f1 zero_le_one nf
    linarith
  have fpos : 0 < f := by linarith
  have opos : 0 < o := by linarith
  have tpos : 0 < t := by
    by_contra h
    have t0 : t = 0 := le_antisymm (not_lt.mp h) nt
    have w0 : w = 0 := le_antisymm (by linarith) nw
    have h0 : o * f = 0 := by rw [← e2, w0, mul_zero]
    have h1 : 0 < o * f := mul_pos opos fpos
    linarith
  obtain ⟨hft, hz, hw⟩ := character_core f t z o w fpos tpos opos e1 e2 e3
  have fle : f ≤ 1 := by
    by_contra h
    push_neg at h
    have := mul_lt_mul_of_pos_right h tpos
    linarith
  have hf1 : f = 1 := le_antisymm fle f1
  have ht1 : t = 1 := by rw [← hft]; exact hf1
  have ho1 : o = 1 := by
    apply le_antisymm _ o1
    rw [← hw]; linarith
  exact ⟨hf1, ht1, by rw [hz]; exact ho1, ho1, by rw [hw]; exact ho1⟩

/-! ### Diagonals of products -/

/-- Diagonal of a product of three letters in an upper triangular interpretation. -/
theorem diag_mul3_of_triangular (I : MatrixInterp d) (hT : I.IsUpperTriangular) (a b c : Sym)
    (i : Fin (d + 1)) :
    (I.mat a * (I.mat b * I.mat c)) i i = I.mat a i i * (I.mat b i i * I.mat c i i) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [diag_mul_of_triangular I hT]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hT a i k h, zero_mul]
    · have hz : (I.mat b * I.mat c) k i = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro m _
        rcases lt_or_ge m k with h' | h'
        · rw [hT b k m h', zero_mul]
        · rw [hT c m i (lt_of_lt_of_le h h'), mul_zero]
      rw [hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **The five marker rules on the diagonal** (upper triangular, any dimension):
`f▷ → ▷`, `t▷ → 2▷`, `◁0 → ◁t`, `◁1 → ◁ff`, `◁2 → ◁ft`. -/
theorem marker_diag_ineqs (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (i : Fin (d + 1)) :
    I.mat .rmark i i ≤ I.mat .f i i * I.mat .rmark i i ∧
    I.mat .d2 i i * I.mat .rmark i i ≤ I.mat .t i i * I.mat .rmark i i ∧
    I.mat .lmark i i * I.mat .t i i ≤ I.mat .lmark i i * I.mat .d0 i i ∧
    I.mat .lmark i i * (I.mat .f i i * I.mat .f i i) ≤ I.mat .lmark i i * I.mat .d1 i i ∧
    I.mat .lmark i i * (I.mat .f i i * I.mat .t i i) ≤ I.mat .lmark i i * I.mat .d2 i i := by
  have h1 := hw .fR i i
  have el1 : I.eval Rule.fR.lhs = I.mat .f * I.mat .rmark := by
    simp [Rule.lhs, MatrixInterp.eval]
  have er1 : I.eval Rule.fR.rhs = I.mat .rmark := by simp [Rule.rhs, MatrixInterp.eval]
  rw [el1, er1, diag_mul_of_triangular I hT] at h1
  have h2 := diag_rule I hT hw .tR .t .rmark .d2 .rmark rfl rfl i
  have h3 := diag_rule I hT hw .l0 .lmark .d0 .lmark .t rfl rfl i
  have h4 := hw .l1 i i
  have el4 : I.eval Rule.l1.lhs = I.mat .lmark * I.mat .d1 := by
    simp [Rule.lhs, MatrixInterp.eval]
  have er4 : I.eval Rule.l1.rhs = I.mat .lmark * (I.mat .f * I.mat .f) := by
    simp [Rule.rhs, MatrixInterp.eval]
  rw [el4, er4, diag_mul_of_triangular I hT, diag_mul3_of_triangular I hT] at h4
  have h5 := hw .l2 i i
  have el5 : I.eval Rule.l2.lhs = I.mat .lmark * I.mat .d2 := by
    simp [Rule.lhs, MatrixInterp.eval]
  have er5 : I.eval Rule.l2.rhs = I.mat .lmark * (I.mat .f * I.mat .t) := by
    simp [Rule.rhs, MatrixInterp.eval]
  rw [el5, er5, diag_mul_of_triangular I hT, diag_mul3_of_triangular I hT] at h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### LU-C-L6 -/

/-- **Characters, sharp hypotheses.** In an upper triangular weakly orienting
interpretation, at a state where the diagonal entries of `f`, `t` and `1` are positive:
`f_i = t_i` and `0_i = 1_i = 2_i`. -/
theorem character_of_pos (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (i : Fin (d + 1))
    (hf : 0 < I.mat .f i i) (ht : 0 < I.mat .t i i) (h1 : 0 < I.mat .d1 i i) :
    I.mat .f i i = I.mat .t i i ∧ I.mat .d0 i i = I.mat .d1 i i ∧
      I.mat .d2 i i = I.mat .d1 i i := by
  obtain ⟨e1, e2, e3, _⟩ := digit_diag_eqs I hT hw i
  exact character_core _ _ _ _ _ hf ht h1 e1 e2 e3

/-- **LU-C-L6, digit part, as stated.** Where the five digit diagonal entries are positive
they form a character: `θ_f = θ_t = β` and `θ_0 = θ_1 = θ_2 = δ`. -/
theorem character_L6 (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (i : Fin (d + 1))
    (hpos : ∀ σ : Sym, σ ≠ .lmark → σ ≠ .rmark → 0 < I.mat σ i i) :
    ∃ β δ : ℝ, 0 < β ∧ 0 < δ ∧ I.mat .f i i = β ∧ I.mat .t i i = β ∧
      I.mat .d0 i i = δ ∧ I.mat .d1 i i = δ ∧ I.mat .d2 i i = δ := by
  have hf := hpos .f (by decide) (by decide)
  have ht := hpos .t (by decide) (by decide)
  have h1 := hpos .d1 (by decide) (by decide)
  obtain ⟨a, b, c⟩ := character_of_pos I hT hw i hf ht h1
  exact ⟨I.mat .t i i, I.mat .d1 i i, ht, h1, a, rfl, b, rfl, c⟩

/-- **States carrying both markers are unit states.** In an upper triangular weakly
orienting interpretation, at a state where the diagonal entries of `◁` and `▷` are
positive, the diagonal entries of all five digits are `1`. -/
theorem diag_one_of_markers_pos (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (i : Fin (d + 1))
    (hl : 0 < I.mat .lmark i i) (hr : 0 < I.mat .rmark i i) :
    I.mat .f i i = 1 ∧ I.mat .t i i = 1 ∧ I.mat .d0 i i = 1 ∧ I.mat .d1 i i = 1 ∧
      I.mat .d2 i i = 1 := by
  obtain ⟨e1, e2, e3, _⟩ := digit_diag_eqs I hT hw i
  obtain ⟨m1, m2, _, m4, m5⟩ := marker_diag_ineqs I hT hw i
  exact markers_core _ _ _ _ _ _ _ (I.nonneg _ _ _) (I.nonneg _ _ _) (I.nonneg _ _ _)
    hl hr e1 e2 e3 m1 m2 m4 m5

/-- **LU-C-L6, marker part, as stated.** If both marker entries are positive at a state
whose digit entries form the character `(β, δ)`, then `β = δ = 1`. -/
theorem character_L6_markers (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (i : Fin (d + 1))
    (hl : 0 < I.mat .lmark i i) (hr : 0 < I.mat .rmark i i) (β δ : ℝ)
    (hβ : I.mat .f i i = β) (hδ : I.mat .d1 i i = δ) : β = 1 ∧ δ = 1 := by
  obtain ⟨a, _, _, b, _⟩ := diag_one_of_markers_pos I hT hw i hl hr
  exact ⟨hβ ▸ a, hδ ▸ b⟩

end LogicUnity.Lanes.FableC1

#print axioms LogicUnity.Lanes.FableC1.character_of_pos
#print axioms LogicUnity.Lanes.FableC1.character_L6
#print axioms LogicUnity.Lanes.FableC1.marker_diag_ineqs
#print axioms LogicUnity.Lanes.FableC1.diag_one_of_markers_pos
#print axioms LogicUnity.Lanes.FableC1.character_L6_markers
