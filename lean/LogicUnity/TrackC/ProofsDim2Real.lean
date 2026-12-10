import LogicUnity.TrackC.ProofsReal

/-!
# LogicUnity.TrackC.ProofsDim2Real

`Target_Dim2General`: no matrix interpretation of dimension 2 with non-negative **real**
entries and first diagonal entries at least 1 orients all rules of `𝒯` weakly and any rule
strictly (notes C-R10).

Outside the residual class of `dim2_real_residual` this is `ProofsReal.lean`.  Inside it
(`◁` enters the middle state, `f` contracts there):

* the derivation `◁2▷ → ◁ft▷ → ◁f2▷` says `V(◁2▷) ≥ V(◁f2▷)`; since `◁` enters the middle
  state and the rule `f▷ → ▷` is weakly decreasing, this forces the last column of
  `D₂ D_▷` to dominate the last column of `D_▷` (`col_two_ge`);
* hence appending `2`s before `▷` never lowers the potential (`col_two_two_ge`);
* and `◁000▷ →⁺ ◁00022▷` (27 reaches 251), a derivation using all eleven rules
  (`cert27`).
-/

namespace LogicUnity.TrackC

open Matrix

/-- `◁000▷`. -/
def s27 : List Sym := [.lmark, .d0, .d0, .d0, .rmark]
/-- `◁00022▷`. -/
def e251 : List Sym := [.lmark, .d0, .d0, .d0, .d2, .d2, .rmark]

def cert27 : List (Rule × ℕ) :=
  [
   (.l0, 0), (.t0, 1), (.t0, 2), (.tR, 3), (.l1, 0), (.f1, 2), (.f0, 1), (.t2, 3),
   (.tR, 4), (.f2, 2), (.f2, 3), (.fR, 4), (.l0, 0), (.t1, 1), (.f1, 2), (.tR, 3),
   (.l2, 0), (.t0, 2), (.f1, 1), (.t2, 3), (.tR, 4), (.t2, 2), (.t2, 3), (.tR, 4),
   (.l0, 0), (.t2, 1), (.t2, 2), (.t2, 3), (.tR, 4), (.l2, 0), (.t2, 2), (.f2, 1),
   (.t2, 3), (.f2, 2), (.t2, 4), (.tR, 5), (.f2, 3), (.f2, 4), (.fR, 5), (.l1, 0),
   (.f1, 2), (.f0, 1), (.t1, 3), (.f1, 4), (.tR, 5), (.f2, 2), (.f0, 3), (.f2, 4),
   (.fR, 5), (.l0, 0), (.t1, 1), (.f0, 2), (.f1, 3), (.tR, 4), (.l2, 0), (.t0, 2),
   (.f1, 1), (.t0, 3), (.t1, 2), (.t2, 4), (.tR, 5), (.f2, 3), (.f2, 4), (.fR, 5),
   (.l0, 0), (.t2, 1), (.t1, 2), (.f1, 3), (.tR, 4), (.l2, 0), (.t2, 2), (.f2, 1),
   (.t0, 3), (.f1, 2), (.t2, 4), (.tR, 5), (.t2, 3), (.t2, 4), (.tR, 5), (.l1, 0),
   (.f0, 2), (.f0, 1), (.f2, 3), (.f1, 2), (.f2, 4), (.f2, 5), (.fR, 6), (.t1, 3),
   (.f1, 4), (.tR, 5), (.l0, 0), (.t0, 1), (.t2, 2), (.t0, 3), (.t2, 4), (.tR, 5),
   (.l1, 0), (.f2, 2), (.f1, 1), (.f1, 3), (.t0, 2), (.t2, 4), (.t2, 3), (.t2, 5),
   (.tR, 6), (.t2, 4), (.t2, 5), (.tR, 6), (.l0, 0), (.t1, 1), (.f2, 2), (.f2, 3),
   (.f2, 4), (.f2, 5), (.fR, 6), (.l2, 0), (.t1, 2), (.f1, 3), (.f2, 1), (.f0, 2),
   (.t1, 4), (.f1, 5), (.tR, 6), (.f2, 3), (.f0, 4), (.f2, 5), (.fR, 6), (.l1, 0),
   (.f0, 2), (.f0, 1), (.f1, 3), (.f0, 2), (.t0, 4), (.f1, 3), (.t1, 5), (.fR, 6),
   (.t2, 4), (.tR, 5)
  ]

def cert27Pos : Rule → ℕ
  | .fR => 4
  | .tR => 3
  | .f0 => 1
  | .f1 => 2
  | .f2 => 2
  | .t0 => 1
  | .t1 => 1
  | .t2 => 3
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0

set_option maxRecDepth 100000 in
theorem cert27_runs : runDerivation cert27 s27 = some e251 := by decide
theorem cert27_mem (r : Rule) : (r, cert27Pos r) ∈ cert27 := by cases r <;> decide

/-- `◁2▷ → ◁ft▷ → ◁f2▷`. -/
theorem rewrites_five_eight :
    Rewrites [.lmark, .d2, .rmark] [.lmark, .f, .d2, .rmark] :=
  Rewrites.step (r := .l2) ⟨[], [.rmark], rfl, rfl⟩
    (Rewrites.step (r := .tR) ⟨[.lmark, .f], [], rfl, rfl⟩ (Rewrites.refl _))

theorem mul_apply_three (A B : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

section

variable (I : MatrixInterp 2)

/-- In the residual class the last column of `D₂ D_▷` dominates the last column of `D_▷`. -/
theorem col_two_ge (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hf : I.mat .f 1 1 < 1) (hL : 0 < I.mat .lmark 0 1) :
    ∀ j, I.mat .rmark j 2 ≤ (I.mat .d2 * I.mat .rmark) j 2 := by
  set W := I.mat .d2 * I.mat .rmark with hW
  have hWnn : ∀ i j, 0 ≤ W i j := fun i j => by
    rw [hW, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _)
  -- bottom entry of W
  have hW2 : W 2 2 = 1 := by
    have := I.eval_bottom [.d2, .rmark] (Fin.last 2)
    rw [if_pos rfl] at this
    have e : I.eval [.d2, .rmark] = W := by simp [MatrixInterp.eval, hW]
    rw [e] at this
    exact this
  have hR2 : I.mat .rmark 2 2 = 1 := by
    have := I.bottom_row .rmark (Fin.last 2)
    rw [if_pos rfl] at this
    exact this
  have hF20 : I.mat .f 2 0 = 0 := by
    have := I.bottom_row .f 0; rwa [if_neg (by decide)] at this
  have hF21 : I.mat .f 2 1 = 0 := by
    have := I.bottom_row .f 1; rwa [if_neg (by decide)] at this
  have hF22 : I.mat .f 2 2 = 1 := by
    have := I.bottom_row .f (Fin.last 2); rwa [if_pos rfl] at this
  -- p ≥ u_▷
  have hp : I.mat .rmark 0 2 ≤ W 0 2 :=
    first_entry_mul_ge (I.nonneg .d2) (I.nonneg .rmark) (h00 .d2) 2
  -- the rule f▷ → ▷ at the middle row
  have hfR : I.mat .rmark 1 2 ≤ (I.mat .f * I.mat .rmark) 1 2 := by
    have := hw .fR 1 2
    simpa [Rule.lhs, Rule.rhs, MatrixInterp.eval] using this
  rw [mul_apply_three, hR2] at hfR
  -- V(◁2▷) ≥ V(◁f2▷)
  have hder := I.rewrites_matGE hw rewrites_five_eight 0 (Fin.last 2)
  have e1 : I.eval [.lmark, .d2, .rmark] = I.mat .lmark * W := by
    simp [MatrixInterp.eval, hW]
  have e2 : I.eval [.lmark, .f, .d2, .rmark] = I.mat .lmark * (I.mat .f * W) := by
    simp [MatrixInterp.eval, hW]
  rw [e1, e2] at hder
  have hder' : (I.mat .lmark * (I.mat .f * W)) 0 2 ≤ (I.mat .lmark * W) 0 2 := hder
  rw [mul_apply_three, mul_apply_three (I.mat .lmark) W, mul_apply_three (I.mat .f) W 0 2,
    mul_apply_three (I.mat .f) W 1 2, mul_apply_three (I.mat .f) W 2 2, hF20, hF21, hF22, hW2] at hder'
  have hq : I.mat .rmark 1 2 ≤ W 1 2 := by
    have hL0 := h00 .lmark
    have hf0 := h00 .f
    have n1 := I.nonneg .f 0 1
    have n2 := I.nonneg .f 0 2
    have n3 := I.nonneg .f 1 0
    have n4 := I.nonneg .f 1 2
    have n5 := I.nonneg .lmark 0 2
    have p0 := hWnn 0 2
    have q0 := hWnn 1 2
    have r0 := I.nonneg .rmark 0 2
    have r1 := I.nonneg .rmark 1 2
    -- from hder': the middle-state term is non-positive
    have key : I.mat .f 1 0 * W 0 2 + I.mat .f 1 1 * W 1 2 + I.mat .f 1 2 ≤ W 1 2 := by
      by_contra hcon
      have hpos : 0 < I.mat .f 1 0 * W 0 2 + I.mat .f 1 1 * W 1 2 + I.mat .f 1 2 - W 1 2 := by
        linarith [not_le.1 hcon]
      have h1 := mul_pos hL hpos
      have h2 : 0 ≤ I.mat .lmark 0 0 *
          ((I.mat .f 0 0 - 1) * W 0 2 + I.mat .f 0 1 * W 1 2 + I.mat .f 0 2) := by
        apply mul_nonneg (le_trans zero_le_one hL0)
        have := mul_nonneg (sub_nonneg.2 hf0) p0
        have := mul_nonneg n1 q0
        linarith
      simp only [mul_one, zero_mul, add_zero, zero_add] at hder'
      nlinarith
    by_contra hcon
    have hlt : W 1 2 < I.mat .rmark 1 2 := not_le.1 hcon
    have h3 := mul_le_mul_of_nonneg_left hp n3
    have h4 : (1 - I.mat .f 1 1) * W 1 2 < (1 - I.mat .f 1 1) * I.mat .rmark 1 2 :=
      mul_lt_mul_of_pos_left hlt (sub_pos.2 hf)
    simp only [mul_one] at hfR
    nlinarith
  intro j
  fin_cases j
  · exact hp
  · exact hq
  · show I.mat .rmark 2 2 ≤ W 2 2
    rw [hR2, hW2]

/-- Appending `22` before `▷` does not lower the last column. -/
theorem col_two_two_ge (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hf : I.mat .f 1 1 < 1) (hL : 0 < I.mat .lmark 0 1) :
    ∀ j, I.mat .rmark j 2 ≤ (I.mat .d2 * (I.mat .d2 * I.mat .rmark)) j 2 := by
  have h1 := col_two_ge I h00 hw hf hL
  intro j
  refine (h1 j).trans ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h1 k) (I.nonneg _ _ _)

end

/-- **`Target_Dim2General`**: real dimension 2. -/
theorem target_dim2General : Target_Dim2General := by
  intro I h00 hw r hs
  obtain ⟨hf, _, _, hL, _⟩ := dim2_real_residual I h00 hw r hs
  refine no_strict_of_cert I hw h00 cert27 s27 e251 cert27_runs cert27Pos cert27_mem ?_ r hs
  have hcol := col_two_two_ge I h00 hw hf hL
  have hR' : I.eval [.rmark] = I.mat .rmark := by simp [MatrixInterp.eval]
  have es : I.eval s27 = I.eval [.lmark, .d0, .d0, .d0] * I.mat .rmark := by
    rw [← hR', ← I.eval_append]; rfl
  have ee : I.eval e251 =
      I.eval [.lmark, .d0, .d0, .d0] * (I.mat .d2 * (I.mat .d2 * I.mat .rmark)) := by
    have : I.eval [.d2, .d2, .rmark] = I.mat .d2 * (I.mat .d2 * I.mat .rmark) := by
      simp [MatrixInterp.eval]
    rw [← this, ← I.eval_append]; rfl
  rw [es, ee, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcol k) (I.eval_nonneg _ _ _)

end LogicUnity.TrackC

#print axioms LogicUnity.TrackC.cert27_runs
#print axioms LogicUnity.TrackC.target_dim2General
