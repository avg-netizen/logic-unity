import LogicUnity.TrackC.ProofsDim3

/-!
# LogicUnity.TrackC.ProofsTrim

Two statements in every dimension (notes C-R13).

* `first_entries_one` — if the first state is never re-entered (in every matrix the first
  column vanishes below its top entry; in particular for upper triangular
  interpretations), then weak orientation forces the first diagonal entries of
  `f, t, 0, 1, 2` to be exactly `1`.
* `no_strict_of_isolated_col`, `no_strict_of_isolated_row` — the restriction argument of
  `ProofsDim3` in dimension `n + 1`: if no interpretation of dimension `n` has a strict
  rule, neither has an interpretation of dimension `n + 1` with an intermediate state
  that receives nothing, or sends nothing.
-/

namespace LogicUnity.TrackC

open Matrix

/-! ### The first diagonal entries -/

/-- The first column vanishes below its top entry. -/
def ColZero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  ∀ k : Fin (n + 1), k ≠ 0 → M k 0 = 0

theorem mul_first {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hB : ColZero B) :
    (A * B) 0 0 = A 0 0 * B 0 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single 0 (fun k _ hk => by rw [hB k hk, mul_zero]) (fun h => ?_)
  exact absurd (Finset.mem_univ _) h

theorem colZero_mul {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : ColZero A)
    (hB : ColZero B) : ColZero (A * B) := by
  intro k hk
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = 0
  · rw [hj, hA k hk, zero_mul]
  · rw [hB j hj, mul_zero]

section first

variable {d : ℕ} (I : MatrixInterp d)
variable (hcol : ∀ σ, ColZero (I.mat σ))

include hcol

theorem eval_colZero : ∀ w : List Sym, ColZero (I.eval w)
  | [] => fun _ hk => Matrix.one_apply_ne hk
  | σ :: w => colZero_mul (hcol σ) (eval_colZero w)

/-- The first entry of a word is the product of the first entries of its letters. -/
theorem eval_first_cons (σ : Sym) (w : List Sym) :
    I.eval (σ :: w) 0 0 = I.mat σ 0 0 * I.eval w 0 0 :=
  mul_first _ _ (eval_colZero I hcol w)

omit hcol in
theorem eval_first_nil : I.eval [] 0 0 = 1 := Matrix.one_apply_eq 0

/-- **If the first state is never re-entered, the first diagonal entries of the five
middle symbols are 1.** -/
theorem first_entries_one (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) :
    I.mat .f 0 0 = 1 ∧ I.mat .t 0 0 = 1 ∧ I.mat .d0 0 0 = 1 ∧ I.mat .d1 0 0 = 1 ∧
      I.mat .d2 0 0 = 1 := by
  have ev : ∀ r : Rule, I.eval r.rhs 0 0 ≤ I.eval r.lhs 0 0 := fun r => hw r 0 0
  have e1 := ev .tR
  have e2 := ev .l0
  have e3 := ev .l1
  have e4 := ev .l2
  have e5 := ev .f1
  have e6 := ev .f2
  have e7 := ev .t0
  have e8 := ev .t1
  simp only [Rule.lhs, Rule.rhs, eval_first_cons I hcol, eval_first_nil I, mul_one] at e1 e2 e3 e4 e5 e6 e7 e8
  have hf := h00 .f
  have ht := h00 .t
  have h0 := h00 .d0
  have h1 := h00 .d1
  have h2 := h00 .d2
  have hl := h00 .lmark
  have hr := h00 .rmark
  set xf := I.mat .f 0 0
  set xt := I.mat .t 0 0
  set x0 := I.mat .d0 0 0
  set x1 := I.mat .d1 0 0
  set x2 := I.mat .d2 0 0
  set xl := I.mat .lmark 0 0
  set xr := I.mat .rmark 0 0
  -- cancel the markers
  have a1 : x2 ≤ xt := le_of_mul_le_mul_right e1 (by linarith)
  have a2 : xt ≤ x0 := le_of_mul_le_mul_left e2 (by linarith)
  have a3 : xf * xf ≤ x1 := le_of_mul_le_mul_left (by linarith [e3, mul_assoc xl xf xf] ) (by linarith : (0:ℝ) < xl)
  have a4 : xf * xt ≤ x2 := le_of_mul_le_mul_left (by linarith [e4, mul_assoc xl xf xt]) (by linarith : (0:ℝ) < xl)
  -- f = 1
  have b1 : xf = 1 := by nlinarith
  rw [b1] at a3 a4 e5 e6 e8
  have b2 : x2 = xt := by linarith
  -- t = 1
  have a5 : x1 ≤ x0 :=
    le_of_mul_le_mul_right (by linarith [e7, mul_comm xt x0] : x1 * xt ≤ x0 * xt) (by linarith)
  have b3 : xt = 1 := by nlinarith
  rw [b3] at b2 a2 e5 e8
  have b4 : x2 = 1 := b2
  have b5 : x1 = 1 := by nlinarith
  have b6 : x0 = 1 := by nlinarith
  exact ⟨b1, b3, b6, b5, b4⟩

end first

/-- Upper triangular interpretations never re-enter the first state. -/
theorem colZero_of_upperTriangular {d : ℕ} (I : MatrixInterp d) (h : I.IsUpperTriangular) :
    ∀ σ, ColZero (I.mat σ) := fun σ k hk =>
  h σ k 0 (Fin.pos_of_ne_zero hk)

/-- For an upper triangular interpretation the first diagonal entries of `f, t, 0, 1, 2`
are 1. -/
theorem triangular_first_entries_one {d : ℕ} (I : MatrixInterp d) (h : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) :
    I.mat .f 0 0 = 1 ∧ I.mat .t 0 0 = 1 ∧ I.mat .d0 0 0 = 1 ∧ I.mat .d1 0 0 = 1 ∧
      I.mat .d2 0 0 = 1 :=
  first_entries_one I (colZero_of_upperTriangular I h) h00 hw

/-! ### Restriction in every dimension -/

/-- The interpretation of dimension `n` on the states other than `m`. -/
def restrictN {n : ℕ} (I : MatrixInterp (n + 1)) (m : Fin (n + 2)) (hml : m ≠ Fin.last (n + 1)) :
    MatrixInterp n where
  mat σ := fun i j => I.mat σ (m.succAbove i) (m.succAbove j)
  nonneg σ i j := I.nonneg σ _ _
  bottom_row σ j := by
    show I.mat σ (m.succAbove (Fin.last n)) (m.succAbove j) = _
    rw [Fin.succAbove_ne_last_last hml, I.bottom_row]
    by_cases hj : j = Fin.last n
    · subst hj; rw [Fin.succAbove_ne_last_last hml]; simp
    · rw [if_neg hj, if_neg]
      intro h
      exact hj (Fin.succAbove_right_inj.1 (h.trans (Fin.succAbove_ne_last_last hml).symm))

theorem eval_row_zeroN {n : ℕ} (I : MatrixInterp (n + 1)) (m : Fin (n + 2))
    (hrow : ∀ σ j, j ≠ m → I.mat σ m j = 0) :
    ∀ (w : List Sym) (j : Fin (n + 2)), j ≠ m → I.eval w m j = 0
  | [], j, hj => Matrix.one_apply_ne (Ne.symm hj)
  | σ :: w, j, hj => by
    show (I.mat σ * I.eval w) m j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = m
    · rw [hk, eval_row_zeroN I m hrow w j hj, mul_zero]
    · rw [hrow σ k hk, zero_mul]

theorem eval_restrictN {n : ℕ} (I : MatrixInterp (n + 1)) (m : Fin (n + 2))
    (hml : m ≠ Fin.last (n + 1))
    (hskip : ∀ σ (w : List Sym) (i j : Fin (n + 1)),
      I.mat σ (m.succAbove i) m * I.eval w m (m.succAbove j) = 0) :
    ∀ (w : List Sym) (i j : Fin (n + 1)),
      (restrictN I m hml).eval w i j = I.eval w (m.succAbove i) (m.succAbove j)
  | [], i, j => by
    show (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j = (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) _ _
    by_cases h : i = j
    · subst h; simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun h' => h (Fin.succAbove_right_inj.1 h'))]
  | σ :: w, i, j => by
    show ((restrictN I m hml).mat σ * (restrictN I m hml).eval w) i j =
      (I.mat σ * I.eval w) (m.succAbove i) (m.succAbove j)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succAbove _ m, hskip σ w i j, zero_add]
    exact Finset.sum_congr rfl fun k _ => by
      rw [eval_restrictN I m hml hskip w k j]; rfl

/-- What "no strict rule in dimension `n`" means. -/
def NoStrict (n : ℕ) : Prop :=
  ∀ J : MatrixInterp n, (∀ σ, 1 ≤ J.mat σ 0 0) → J.WeaklyOrients → ∀ r : Rule, ¬ J.StrictlyOrients r

theorem no_strict_of_restrictN {n : ℕ} (hprev : NoStrict n) (I : MatrixInterp (n + 1))
    (m : Fin (n + 2)) (hm0 : m ≠ 0) (hml : m ≠ Fin.last (n + 1))
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hskip : ∀ σ (w : List Sym) (i j : Fin (n + 1)),
      I.mat σ (m.succAbove i) m * I.eval w m (m.succAbove j) = 0) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  intro r hs
  have hev := eval_restrictN I m hml hskip
  have h0 : m.succAbove (0 : Fin (n + 1)) = 0 := Fin.succAbove_ne_zero_zero hm0
  have hl : m.succAbove (Fin.last n) = Fin.last (n + 1) := Fin.succAbove_ne_last_last hml
  refine hprev (restrictN I m hml) ?_ ?_ r ?_
  · intro σ
    show 1 ≤ I.mat σ (m.succAbove 0) (m.succAbove 0)
    rw [h0]; exact h00 σ
  · intro r' i j
    rw [hev, hev]
    exact hw r' _ _
  · show (restrictN I m hml).eval r.rhs 0 (Fin.last n) < (restrictN I m hml).eval r.lhs 0 (Fin.last n)
    rw [hev, hev, h0, hl]
    exact hs

/-- **Trim, one state, any dimension**: an intermediate state that receives nothing can be
removed. -/
theorem no_strict_of_isolated_col {n : ℕ} (hprev : NoStrict n) (I : MatrixInterp (n + 1))
    (m : Fin (n + 2)) (hm0 : m ≠ 0) (hml : m ≠ Fin.last (n + 1))
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hcol : ∀ σ i, i ≠ m → I.mat σ i m = 0) : ∀ r : Rule, ¬ I.StrictlyOrients r :=
  no_strict_of_restrictN hprev I m hm0 hml h00 hw fun σ _ i _ => by
    rw [hcol σ _ (Fin.succAbove_ne m i), zero_mul]

/-- **Trim, one state, any dimension**: an intermediate state that sends nothing can be
removed. -/
theorem no_strict_of_isolated_row {n : ℕ} (hprev : NoStrict n) (I : MatrixInterp (n + 1))
    (m : Fin (n + 2)) (hm0 : m ≠ 0) (hml : m ≠ Fin.last (n + 1))
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hrow : ∀ σ j, j ≠ m → I.mat σ m j = 0) : ∀ r : Rule, ¬ I.StrictlyOrients r :=
  no_strict_of_restrictN hprev I m hm0 hml h00 hw fun σ w _ j => by
    rw [eval_row_zeroN I m hrow w _ (Fin.succAbove_ne m j), mul_zero]

/-- Dimension 2 is settled, so dimension 3 with an isolated state is (as in `ProofsDim3`). -/
theorem noStrict_two : NoStrict 2 := fun J h00 hw r => target_dim2General J h00 hw r

end LogicUnity.TrackC

#print axioms LogicUnity.TrackC.first_entries_one
#print axioms LogicUnity.TrackC.triangular_first_entries_one
#print axioms LogicUnity.TrackC.no_strict_of_isolated_col
#print axioms LogicUnity.TrackC.no_strict_of_isolated_row
