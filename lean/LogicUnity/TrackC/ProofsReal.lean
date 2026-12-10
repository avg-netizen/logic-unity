import LogicUnity.TrackC.ProofsOrbit

/-!
# LogicUnity.TrackC.ProofsReal

Statements over the reals, in every dimension, that narrow `Target_Dim2General` and the
triangular targets (notes C-R09).  All use orbit certificates replayed by the kernel.

* `cert73`, `cert31` : the derivations `◁tf³1▷ →⁺ ◁tf⁶1▷` (73 reaches 577) and
  `◁t1²▷ →⁺ ◁t1⁴▷` (31 reaches 283), each using all eleven rules.
* `theorem_S_f`, `theorem_S_one` : if the matrix of `f` (resp. of `1`) has all diagonal
  entries at least 1, no rule is strict.  With `theorem_S` (digits `0` and `2`): a strict
  rule needs `f`, `1`, and one of `0`, `2` each to have a diagonal entry below 1.
* `theorem_marker_left`, `theorem_marker_right` : if the first row of the matrix of `◁`
  vanishes on the intermediate states, or the last column of the matrix of `▷` does, no
  rule is strict (the end of `cert47` is its start with `20` inserted after `◁`, and also
  with `02` inserted before `▷`).
* `triangular_rmark_pos` : for upper triangular interpretations, if `▷` has positive
  diagonal entries then `f` has diagonal entries at least 1, hence no rule is strict.
-/

namespace LogicUnity.TrackC

open Matrix

variable {d : ℕ}

/-- The certificate principle for an arbitrary replayed derivation. -/
theorem no_strict_of_cert (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (path : List (Rule × ℕ)) (s e : List Sym)
    (hrun : runDerivation path s = some e) (pos : Rule → ℕ) (hmem : ∀ r, (r, pos r) ∈ path)
    (hdom : I.eval s 0 (Fin.last d) ≤ I.eval e 0 (Fin.last d)) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  intro r hs
  obtain ⟨m₁, m₂, h1, h2, h3⟩ := runDerivation_uses path s e r (pos r) hrun (hmem r)
  have a1 := I.rewrites_matGE hw h1 0 (Fin.last d)
  have a2 := I.step_strict hw h00 hs h2
  have a3 := I.rewrites_matGE hw h3 0 (Fin.last d)
  linarith

/-! ### Two more certificates -/

/-- `◁tfff1▷`. -/
def s73 : List Sym := [.lmark, .t, .f, .f, .f, .d1, .rmark]
/-- `◁tffffff1▷`. -/
def e577 : List Sym := [.lmark, .t, .f, .f, .f, .f, .f, .f, .d1, .rmark]

def cert73 : List (Rule × ℕ) :=
  [
   (.f1, 4), (.tR, 5), (.f0, 3), (.f0, 2), (.f2, 4), (.fR, 5), (.f1, 3), (.tR, 4),
   (.t0, 1), (.t0, 2), (.t2, 3), (.tR, 4), (.l1, 0), (.f1, 2), (.f0, 1), (.t2, 3),
   (.f2, 2), (.t2, 4), (.tR, 5), (.f2, 3), (.f2, 4), (.fR, 5), (.l0, 0), (.t1, 1),
   (.f1, 2), (.t1, 3), (.fR, 4), (.l2, 0), (.t0, 2), (.f1, 1), (.t2, 3), (.tR, 4),
   (.t2, 2), (.t2, 3), (.tR, 4), (.l0, 0), (.t2, 1), (.t2, 2), (.t2, 3), (.tR, 4),
   (.l2, 0), (.t2, 2), (.f2, 1), (.t2, 3), (.f2, 2), (.t2, 4), (.tR, 5), (.f2, 3),
   (.f2, 4), (.fR, 5), (.l1, 0), (.f1, 2), (.f0, 1), (.t1, 3), (.f1, 4), (.tR, 5),
   (.f2, 2), (.f0, 3), (.f2, 4), (.fR, 5), (.l0, 0), (.t1, 1), (.f0, 2), (.f1, 3),
   (.tR, 4), (.l2, 0), (.t0, 2), (.f1, 1), (.t0, 3), (.t1, 2), (.t2, 4), (.tR, 5),
   (.f2, 3), (.f2, 4), (.fR, 5), (.l0, 0), (.t2, 1), (.t1, 2), (.f1, 3), (.tR, 4),
   (.l2, 0), (.t2, 2), (.f2, 1), (.t0, 3), (.f1, 2), (.t2, 4), (.tR, 5), (.t2, 3),
   (.t2, 4), (.tR, 5), (.l1, 0), (.f0, 2), (.f0, 1), (.f2, 3), (.f1, 2), (.f2, 4),
   (.f2, 5), (.fR, 6), (.t1, 3), (.f1, 4), (.tR, 5), (.l0, 0), (.t0, 1), (.t2, 2),
   (.t0, 3), (.t2, 4), (.tR, 5), (.l1, 0), (.f2, 2), (.f1, 1), (.f1, 3), (.t0, 2),
   (.t2, 4), (.t2, 3), (.t2, 5), (.tR, 6), (.t2, 4), (.t2, 5), (.tR, 6), (.l0, 0),
   (.t1, 1), (.f2, 2), (.f2, 3), (.f2, 4), (.f2, 5), (.fR, 6), (.l2, 0), (.t1, 2),
   (.f1, 3), (.f2, 1), (.f0, 2), (.t1, 4), (.f1, 5), (.tR, 6), (.f2, 3), (.f0, 4),
   (.f2, 5), (.fR, 6), (.l1, 0), (.f0, 2), (.f0, 1), (.f1, 3), (.f0, 2), (.t0, 4),
   (.f1, 3), (.t1, 5), (.fR, 6), (.t2, 4), (.tR, 5), (.l0, 0), (.t0, 1), (.t0, 2),
   (.t2, 3), (.t2, 4), (.tR, 5), (.l1, 0), (.f1, 2), (.f0, 1), (.t2, 3), (.f2, 2),
   (.t2, 4), (.f2, 3), (.t2, 5), (.tR, 6), (.f2, 4), (.f2, 5), (.fR, 6), (.l0, 0),
   (.t1, 1), (.f1, 2), (.t1, 3), (.f1, 4), (.tR, 5), (.l2, 0), (.t0, 2), (.f1, 1),
   (.t2, 3), (.t0, 4), (.t2, 2), (.t1, 3), (.t2, 5), (.tR, 6), (.f2, 4), (.f2, 5),
   (.fR, 6), (.l0, 0), (.t2, 1), (.t2, 2), (.t1, 3), (.f1, 4), (.tR, 5), (.l2, 0),
   (.t2, 2), (.f2, 1), (.t2, 3), (.f2, 2), (.t0, 4), (.f1, 3), (.t2, 5), (.tR, 6),
   (.t2, 4), (.t2, 5), (.tR, 6), (.l1, 0), (.f1, 2), (.f0, 1), (.t0, 3), (.f1, 2),
   (.t2, 4), (.t2, 3), (.t2, 5), (.t2, 4), (.t2, 6), (.tR, 7), (.t2, 5), (.t2, 6),
   (.tR, 7), (.l0, 0), (.t0, 1), (.t2, 2), (.t2, 3), (.t2, 4), (.t2, 5), (.t2, 6),
   (.tR, 7), (.l1, 0), (.f2, 2), (.f1, 1), (.f2, 3), (.f2, 4), (.f2, 5), (.f2, 6),
   (.f2, 7), (.fR, 8), (.t1, 2), (.f1, 3), (.t1, 4), (.f1, 5), (.t1, 6), (.fR, 7),
   (.l0, 0), (.t2, 1), (.t0, 2), (.t2, 3), (.t0, 4), (.t2, 5), (.tR, 6), (.l2, 0),
   (.t1, 2), (.f2, 1), (.f2, 3), (.f1, 2), (.f1, 4), (.t0, 3), (.t2, 5), (.t2, 4),
   (.t2, 6), (.tR, 7), (.t2, 5), (.t2, 6), (.tR, 7), (.l1, 0), (.f0, 2), (.f0, 1),
   (.f1, 3), (.f0, 2), (.t2, 4), (.f2, 3), (.t2, 5), (.f2, 4), (.t2, 6), (.f2, 5),
   (.t2, 7), (.tR, 8), (.f2, 6), (.f2, 7), (.fR, 8), (.l0, 0), (.t0, 1), (.t1, 2),
   (.f1, 3), (.t1, 4), (.f1, 5), (.t1, 6), (.fR, 7), (.l1, 0), (.f2, 2), (.f0, 3),
   (.f1, 1), (.f2, 4), (.f0, 5), (.f2, 6), (.fR, 7), (.t0, 2), (.t1, 3), (.f0, 4),
   (.l0, 0), (.t1, 1), (.f2, 2), (.f0, 3), (.l2, 0), (.t1, 2), (.f0, 3), (.f2, 1),
   (.f0, 2), (.l1, 0), (.f0, 2), (.f0, 1), (.l0, 0)
  ]

def cert73Pos : Rule → ℕ
  | .fR => 5
  | .tR => 5
  | .f0 => 3
  | .f1 => 4
  | .f2 => 4
  | .t0 => 1
  | .t1 => 1
  | .t2 => 3
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0

set_option maxRecDepth 100000 in
theorem cert73_runs : runDerivation cert73 s73 = some e577 := by decide
set_option maxRecDepth 100000 in
theorem cert73_mem (r : Rule) : (r, cert73Pos r) ∈ cert73 := by cases r <;> decide

/-- `◁t11▷`. -/
def s31 : List Sym := [.lmark, .t, .d1, .d1, .rmark]
/-- `◁t1111▷`. -/
def e283 : List Sym := [.lmark, .t, .d1, .d1, .d1, .d1, .rmark]

def cert31 : List (Rule × ℕ) :=
  [
   (.t1, 1), (.f1, 2), (.tR, 3), (.l2, 0), (.t0, 2), (.f1, 1), (.t2, 3), (.tR, 4),
   (.t2, 2), (.t2, 3), (.tR, 4), (.l0, 0), (.t2, 1), (.t2, 2), (.t2, 3), (.tR, 4),
   (.l2, 0), (.t2, 2), (.f2, 1), (.t2, 3), (.f2, 2), (.t2, 4), (.tR, 5), (.f2, 3),
   (.f2, 4), (.fR, 5), (.l1, 0), (.f1, 2), (.f0, 1), (.t1, 3), (.f1, 4), (.tR, 5),
   (.f2, 2), (.f0, 3), (.f2, 4), (.fR, 5), (.l0, 0), (.t1, 1), (.f0, 2), (.f1, 3),
   (.tR, 4), (.l2, 0), (.t0, 2), (.f1, 1), (.t0, 3), (.t1, 2), (.t2, 4), (.tR, 5),
   (.f2, 3), (.f2, 4), (.fR, 5), (.l0, 0), (.t2, 1), (.t1, 2), (.f1, 3), (.tR, 4),
   (.l2, 0), (.t2, 2), (.f2, 1), (.t0, 3), (.f1, 2), (.t2, 4), (.tR, 5), (.t2, 3),
   (.t2, 4), (.tR, 5), (.l1, 0), (.f0, 2), (.f0, 1), (.f2, 3), (.f1, 2), (.f2, 4),
   (.f2, 5), (.fR, 6), (.t1, 3), (.f1, 4), (.tR, 5), (.l0, 0), (.t0, 1), (.t2, 2),
   (.t0, 3), (.t2, 4), (.tR, 5), (.l1, 0), (.f2, 2), (.f1, 1), (.f1, 3), (.t0, 2),
   (.t2, 4), (.t2, 3), (.t2, 5), (.tR, 6), (.t2, 4), (.t2, 5), (.tR, 6), (.l0, 0),
   (.t1, 1), (.f2, 2), (.f2, 3), (.f2, 4), (.f2, 5), (.fR, 6), (.l2, 0), (.t1, 2),
   (.f1, 3), (.f2, 1), (.f0, 2), (.t1, 4), (.f1, 5), (.tR, 6), (.f2, 3), (.f0, 4),
   (.f2, 5), (.fR, 6), (.l1, 0), (.f0, 2), (.f0, 1), (.f1, 3), (.f0, 2), (.t0, 4),
   (.f1, 3), (.t1, 5), (.fR, 6), (.t2, 4), (.tR, 5), (.l0, 0), (.t0, 1), (.t0, 2),
   (.t2, 3), (.t2, 4), (.tR, 5), (.l1, 0), (.f1, 2), (.f0, 1), (.t2, 3), (.f2, 2),
   (.t2, 4), (.f2, 3), (.t2, 5), (.tR, 6), (.f2, 4), (.f2, 5), (.fR, 6), (.l0, 0)
  ]

def cert31Pos : Rule → ℕ
  | .fR => 5
  | .tR => 3
  | .f0 => 1
  | .f1 => 2
  | .f2 => 1
  | .t0 => 2
  | .t1 => 1
  | .t2 => 3
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0

set_option maxRecDepth 100000 in
theorem cert31_runs : runDerivation cert31 s31 = some e283 := by decide
theorem cert31_mem (r : Rule) : (r, cert31Pos r) ∈ cert31 := by cases r <;> decide

/-! ### Insertion of a block that dominates the identity -/

theorem one_entry_nonneg {n : ℕ} (i j : Fin n) : 0 ≤ (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  rw [Matrix.one_apply]; split_ifs <;> norm_num

/-- If `Y ≥ 1` entrywise then `U * Y * V ≥ U * V` for non-negative `U`, `V`. -/
theorem corner_insert {n : ℕ} {U Y V : Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ i j, 0 ≤ U i j) (hV : ∀ i j, 0 ≤ V i j) (hY : MatGE Y 1) :
    MatGE (U * Y * V) (U * V) := by
  have h1 : MatGE (U * Y) (U * 1) :=
    matGE_mul (matGE_refl U) hY hU (fun i j => (one_entry_nonneg i j).trans (hY i j))
  rw [Matrix.mul_one] at h1
  exact matGE_mul h1 (matGE_refl V) hU hV

theorem eval_cons_cons (I : MatrixInterp d) (a b : Sym) : I.eval [a, b] = I.mat a * I.mat b := by
  simp [MatrixInterp.eval]

theorem matGE_one_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (h : MatGE A 1) : MatGE (A * A) 1 := by
  have := matGE_mul h h one_entry_nonneg hA
  simpa using this

/-- **Theorem S for `f`**: if the matrix of `f` has all diagonal entries at least 1, no
rule is strict.  Every dimension, real entries. -/
theorem theorem_S_f (I : MatrixInterp d) (hw : I.WeaklyOrients) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hf : ∀ i, 1 ≤ I.mat .f i i) : ∀ r : Rule, ¬ I.StrictlyOrients r := by
  apply no_strict_of_cert I hw h00 cert73 s73 e577 cert73_runs cert73Pos cert73_mem
  have hF : MatGE (I.mat .f) 1 := matGE_one_of_diag (I.nonneg .f) hf
  have hY : MatGE (I.eval [.f, .f, .f]) 1 := by
    have e : I.eval [.f, .f, .f] = I.mat .f * (I.mat .f * I.mat .f) := by
      simp [MatrixInterp.eval]
    rw [e]
    have h2 := matGE_one_mul_self (I.nonneg .f) hF
    have := matGE_mul hF h2 one_entry_nonneg
      (fun i j => by
        have := I.eval_nonneg [.f, .f] i j
        rwa [eval_cons_cons] at this)
    simpa using this
  have es : I.eval s73 = I.eval [.lmark, .t, .f, .f, .f] * I.eval [.d1, .rmark] := by
    rw [← I.eval_append]; rfl
  have ee : I.eval e577 =
      I.eval [.lmark, .t, .f, .f, .f] * I.eval [.f, .f, .f] * I.eval [.d1, .rmark] := by
    rw [← I.eval_append, ← I.eval_append]; rfl
  rw [es, ee]
  exact corner_insert (I.eval_nonneg _) (I.eval_nonneg _) hY 0 (Fin.last d)

/-- **Theorem S for `1`**: if the matrix of the digit `1` has all diagonal entries at
least 1, no rule is strict. -/
theorem theorem_S_one (I : MatrixInterp d) (hw : I.WeaklyOrients) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (h1 : ∀ i, 1 ≤ I.mat .d1 i i) : ∀ r : Rule, ¬ I.StrictlyOrients r := by
  apply no_strict_of_cert I hw h00 cert31 s31 e283 cert31_runs cert31Pos cert31_mem
  have hD : MatGE (I.mat .d1) 1 := matGE_one_of_diag (I.nonneg .d1) h1
  have hY : MatGE (I.eval [.d1, .d1]) 1 := by
    rw [eval_cons_cons]; exact matGE_one_mul_self (I.nonneg .d1) hD
  have es : I.eval s31 = I.eval [.lmark, .t, .d1, .d1] * I.eval [.rmark] := by
    rw [← I.eval_append]; rfl
  have ee : I.eval e283 = I.eval [.lmark, .t, .d1, .d1] * I.eval [.d1, .d1] * I.eval [.rmark] := by
    rw [← I.eval_append, ← I.eval_append]; rfl
  rw [es, ee]
  exact corner_insert (I.eval_nonneg _) (I.eval_nonneg _) hY 0 (Fin.last d)

/-! ### Insertion next to a marker -/

theorem first_entry_mul_ge {n : ℕ} {Y X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hY : ∀ i j, 0 ≤ Y i j) (hX : ∀ i j, 0 ≤ X i j) (hY0 : 1 ≤ Y 0 0) (j : Fin (n + 1)) :
    X 0 j ≤ (Y * X) 0 j := by
  rw [Matrix.mul_apply]
  have h1 : Y 0 0 * X 0 j ≤ ∑ k, Y 0 k * X k j :=
    Finset.single_le_sum (f := fun k => Y 0 k * X k j)
      (fun k _ => mul_nonneg (hY 0 k) (hX k j)) (Finset.mem_univ 0)
  have h2 : X 0 j ≤ Y 0 0 * X 0 j := by
    have := mul_le_mul_of_nonneg_right hY0 (hX 0 j)
    simpa using this
  exact h2.trans h1

/-- **Marker theorem, left**: if the first row of the matrix of `◁` vanishes on the
intermediate states, no rule is strict. -/
theorem theorem_marker_left (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hL : ∀ j : Fin (d + 1), j ≠ 0 → j ≠ Fin.last d → I.mat .lmark 0 j = 0) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  apply no_strict_of_dominating I hw h00
  -- e = ◁ · (20) · (202▷),  s = ◁ · (202▷)
  have es : I.eval s47 = I.mat .lmark * I.eval [.d2, .d0, .d2, .rmark] := rfl
  have ee : I.eval e425 = I.mat .lmark * (I.eval [.d2, .d0] * I.eval [.d2, .d0, .d2, .rmark]) := by
    rw [← I.eval_append]; rfl
  rw [es, ee, Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_le_sum
  intro j _
  set X := I.eval [.d2, .d0, .d2, .rmark]
  set Y := I.eval [.d2, .d0]
  by_cases hj0 : j = 0
  · subst hj0
    exact mul_le_mul_of_nonneg_left
      (first_entry_mul_ge (I.eval_nonneg _) (I.eval_nonneg _) (I.eval_first h00 _) _) (I.nonneg _ _ _)
  · by_cases hjl : j = Fin.last d
    · subst hjl
      have hrow : (Y * X) (Fin.last d) (Fin.last d) = X (Fin.last d) (Fin.last d) := by
        have h1 := I.eval_bottom ([.d2, .d0] ++ [.d2, .d0, .d2, .rmark]) (Fin.last d)
        rw [I.eval_append] at h1
        have h2 := I.eval_bottom [.d2, .d0, .d2, .rmark] (Fin.last d)
        exact h1.trans h2.symm
      rw [hrow]
    · rw [hL j hj0 hjl]; simp

/-- **Marker theorem, right**: if the last column of the matrix of `▷` vanishes on the
intermediate states, no rule is strict. -/
theorem theorem_marker_right (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hR : ∀ i : Fin (d + 1), i ≠ 0 → i ≠ Fin.last d → I.mat .rmark i (Fin.last d) = 0) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  apply no_strict_of_dominating I hw h00
  -- e = (◁202) · (02) · ▷,  s = (◁202) · ▷
  have hR' : I.eval [.rmark] = I.mat .rmark := by simp [MatrixInterp.eval]
  have es : I.eval s47 = I.eval [.lmark, .d2, .d0, .d2] * I.mat .rmark := by
    rw [← hR', ← I.eval_append]; rfl
  have ee : I.eval e425 = I.eval [.lmark, .d2, .d0, .d2] * (I.eval [.d0, .d2] * I.mat .rmark) := by
    rw [← hR', ← I.eval_append, ← I.eval_append]; rfl
  rw [es, ee, Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (I.eval_nonneg _ _ _)
  set Y := I.eval [.d0, .d2]
  set R := I.mat .rmark
  by_cases hi0 : i = 0
  · subst hi0
    exact first_entry_mul_ge (I.eval_nonneg _) (I.nonneg .rmark) (I.eval_first h00 _) _
  · by_cases hil : i = Fin.last d
    · subst hil
      have hrow : (Y * R) (Fin.last d) (Fin.last d) = R (Fin.last d) (Fin.last d) := by
        have h1 := I.eval_bottom ([.d0, .d2] ++ [.rmark]) (Fin.last d)
        rw [I.eval_append, hR'] at h1
        have h2 := I.bottom_row .rmark (Fin.last d)
        exact h1.trans h2.symm
      rw [hrow]
    · rw [hR i hi0 hil]
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (I.eval_nonneg _ _ _) (I.nonneg _ _ _)

/-! ### Triangular interpretations -/

/-- In an upper triangular interpretation the diagonal of a product of two symbols is the
product of the diagonals. -/
theorem diag_mul_of_triangular (I : MatrixInterp d) (hT : I.IsUpperTriangular) (a b : Sym)
    (i : Fin (d + 1)) : (I.mat a * I.mat b) i i = I.mat a i i * I.mat b i i := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hT a i k h, zero_mul]
    · rw [hT b k i h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Triangular corollary**: if `▷` has positive diagonal entries in an upper triangular
interpretation, then `f` has diagonal entries at least 1 and no rule is strict. -/
theorem triangular_rmark_pos (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hpos : ∀ i, 0 < I.mat .rmark i i) : ∀ r : Rule, ¬ I.StrictlyOrients r := by
  apply theorem_S_f I hw h00
  intro i
  have h := hw .fR i i
  have el : I.eval Rule.fR.lhs = I.mat .f * I.mat .rmark := by simp [Rule.lhs, MatrixInterp.eval]
  have er : I.eval Rule.fR.rhs = I.mat .rmark := by simp [Rule.rhs, MatrixInterp.eval]
  rw [el, er, diag_mul_of_triangular I hT] at h
  by_contra hlt
  have hlt' : I.mat .f i i < 1 := not_le.1 hlt
  have := mul_lt_mul_of_pos_right hlt' (hpos i)
  linarith

/-! ### What a real interpretation of dimension 2 with a strict rule must look like -/

theorem diag_ge_one_dim2 (I : MatrixInterp 2) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (σ : Sym)
    (h : 1 ≤ I.mat σ 1 1) : ∀ i, 1 ≤ I.mat σ i i := by
  intro i
  fin_cases i
  · exact h00 σ
  · exact h
  · have := I.bottom_row σ (Fin.last 2)
    rw [if_pos rfl] at this
    exact this.ge

/-- **Residual for `Target_Dim2General`.** If a real interpretation of dimension 2 with
first diagonal entries at least 1 orients all rules weakly and some rule strictly, then at
the middle state the matrices of `f` and of `1` have diagonal entry below 1, so has one of
`0`, `2`, and both markers have a positive entry leading through the middle state. -/
theorem dim2_real_residual (I : MatrixInterp 2) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hw : I.WeaklyOrients) (r : Rule) (hs : I.StrictlyOrients r) :
    I.mat .f 1 1 < 1 ∧ I.mat .d1 1 1 < 1 ∧ (I.mat .d0 1 1 < 1 ∨ I.mat .d2 1 1 < 1) ∧
      0 < I.mat .lmark 0 1 ∧ 0 < I.mat .rmark 1 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra h
    exact theorem_S_f I hw h00 (diag_ge_one_dim2 I h00 .f (not_lt.1 h)) r hs
  · by_contra h
    exact theorem_S_one I hw h00 (diag_ge_one_dim2 I h00 .d1 (not_lt.1 h)) r hs
  · by_contra h
    rw [not_or] at h
    exact theorem_S I hw h00 (diag_ge_one_dim2 I h00 .d0 (not_lt.1 h.1))
      (diag_ge_one_dim2 I h00 .d2 (not_lt.1 h.2)) r hs
  · by_contra h
    have h0 : I.mat .lmark 0 1 = 0 := le_antisymm (not_lt.1 h) (I.nonneg _ _ _)
    refine theorem_marker_left I hw h00 (fun j hj0 hjl => ?_) r hs
    fin_cases j
    · exact absurd rfl hj0
    · exact h0
    · exact absurd rfl hjl
  · by_contra h
    have h0 : I.mat .rmark 1 2 = 0 := le_antisymm (not_lt.1 h) (I.nonneg _ _ _)
    refine theorem_marker_right I hw h00 (fun i hi0 hil => ?_) r hs
    fin_cases i
    · exact absurd rfl hi0
    · exact h0
    · exact absurd rfl hil

end LogicUnity.TrackC

#print axioms LogicUnity.TrackC.dim2_real_residual
#print axioms LogicUnity.TrackC.cert73_runs
#print axioms LogicUnity.TrackC.theorem_S_f
#print axioms LogicUnity.TrackC.theorem_S_one
#print axioms LogicUnity.TrackC.theorem_marker_left
#print axioms LogicUnity.TrackC.theorem_marker_right
#print axioms LogicUnity.TrackC.triangular_rmark_pos
