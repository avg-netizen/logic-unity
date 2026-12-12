import LogicUnity.Lanes.AstraC4.FilteredDifferenceDegree
import LogicUnity.Lanes.AstraC2.Components
import LogicUnity.TrackC.ProofsBitMoments
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Mixed differences of full affine words, including the empty-tail offset. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix DifferenceSpace
noncomputable section

private abbrev V4 := Fin 4 → ℝ
private def splitFirst : (Fin 5 → ℝ) →ₗ[ℝ] V4 :=
  LinearMap.pi fun i => LinearMap.proj i.castSucc
private def splitLeadingEval (I : MatrixInterp 4) (u : List Sym) :=
  (I.eval u).submatrix Fin.castSucc Fin.castSucc
private theorem splitLast_mulVec {d : ℕ} (I : MatrixInterp d) (a : Sym) (x : Fin (d+1) → ℝ) :
    (I.mat a *ᵥ x) (Fin.last d) = x (Fin.last d) := by
  simp [Matrix.mulVec, dotProduct, I.bottom_row]
private theorem splitFirst_mulVec (I : MatrixInterp 4) (a : Sym) {x : Fin 5 → ℝ}
    (hx : x (Fin.last 4) = 0) :
    splitFirst (I.mat a *ᵥ x) = leading I a *ᵥ splitFirst x := by
  funext i
  change (I.mat a *ᵥ x) i.castSucc = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hx, mul_zero, add_zero]
  rfl
private theorem split_word_apply {n : ℕ} (F E : Matrix (Fin n) (Fin n) ℝ)
    (m : List Bool) (v : Fin n → ℝ) :
    word F.mulVecLin E.mulVecLin m v = bitTerm F E m *ᵥ v := by
  induction m with
  | nil => simp [DifferenceSpace.word, bitTerm]
  | cons b m ih =>
    cases b <;> simp [DifferenceSpace.word_cons, bitTerm, Module.End.mul_apply, ih,
      Matrix.mulVec_mulVec]

private abbrev H := Fin 5 → ℝ
private abbrev hF (I : MatrixInterp 4) := (I.mat .f).mulVecLin
private abbrev hE (I : MatrixInterp 4) := (I.mat .t - I.mat .f).mulVecLin
private abbrev lF (I : MatrixInterp 4) := (leading I .f).mulVecLin
private abbrev lE (I : MatrixInterp 4) := (leading I .t - leading I .f).mulVecLin

private theorem hE_last (I : MatrixInterp 4) (x : H) : hE I x (Fin.last 4) = 0 := by
  change ((I.mat .t - I.mat .f) *ᵥ x) (Fin.last 4) = 0
  rw [Matrix.sub_mulVec]
  change (I.mat .t *ᵥ x) (Fin.last 4) - (I.mat .f *ᵥ x) (Fin.last 4) = 0
  rw [splitLast_mulVec, splitLast_mulVec, sub_self]

private theorem hE_first (I : MatrixInterp 4) (x : H) (hx : x (Fin.last 4) = 0) :
    splitFirst (hE I x) = lE I (splitFirst x) := by
  change splitFirst ((I.mat .t - I.mat .f) *ᵥ x) = _
  rw [Matrix.sub_mulVec, map_sub, splitFirst_mulVec I .t hx, splitFirst_mulVec I .f hx]
  exact (Matrix.sub_mulVec _ _ _).symm

/-- A homogeneous difference word containing a difference has zero last coordinate. -/
theorem homogeneous_difference_last_zero (I : MatrixInterp 4) (w : List Bool)
    (hw : 1 ≤ w.count true) (x : H) :
    word (hF I) (hE I) w x (Fin.last 4) = 0 := by
  induction w with
  | nil => simp at hw
  | cons b w ih =>
    cases b
    · simp only [word_cons, Bool.false_eq_true, if_false, Module.End.mul_apply]
      exact (splitLast_mulVec I .f _).trans (ih (by simpa using hw))
    · simpa only [word_cons, if_true, Module.End.mul_apply] using
        hE_last I (word (hF I) (hE I) w x)

/-- On the zero-last-coordinate subspace the homogeneous words are exactly
the leading words, without a discarded affine term. -/
theorem homogeneous_difference_on_leading (I : MatrixInterp 4) (w : List Bool)
    (x : H) (hx : x (Fin.last 4) = 0) :
    word (hF I) (hE I) w x (Fin.last 4) = 0 ∧
      splitFirst (word (hF I) (hE I) w x) =
        word (lF I) (lE I) w (splitFirst x) := by
  induction w with
  | nil => exact ⟨hx, rfl⟩
  | cons b w ih =>
    cases b
    · simp only [word_cons, Bool.false_eq_true, if_false, Module.End.mul_apply]
      exact ⟨(splitLast_mulVec I .f _).trans ih.1,
        (splitFirst_mulVec I .f ih.1).trans (congrArg (lF I) ih.2)⟩
    · simp only [word_cons, if_true, Module.End.mul_apply]
      exact ⟨hE_last I _, (hE_first I _ ih.1).trans (congrArg (lE I) ih.2)⟩

private theorem homogeneous_context_on_leading (I : MatrixInterp 4) (u : List Sym)
    (x : H) (hx : x (Fin.last 4) = 0) :
    (I.eval u *ᵥ x) (Fin.last 4) = 0 ∧
      splitFirst (I.eval u *ᵥ x) = splitLeadingEval I u *ᵥ splitFirst x := by
  constructor
  · have row (j : Fin 5) : I.eval u (Fin.last 4) j = if j = Fin.last 4 then 1 else 0 :=
      I.eval_bottom u j
    simpa only [Matrix.mulVec, dotProduct, row, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] using hx
  · funext i
    change (I.eval u *ᵥ x) i.castSucc = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hx, mul_zero, add_zero]
    rfl

private theorem homogeneous_eq_zero {x : H}
    (hl : x (Fin.last 4) = 0) (hf : splitFirst x = 0) : x = 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hl
  · exact congrFun hf j

/-- A leading split bound also bounds the full affine prefix after one additional
right-hand difference. The statement allows every homogeneous input column. -/
theorem homogeneous_split_zero_of_leading (I : MatrixInterp 4) (middle : List Sym)
    (a b : ℕ)
    (zero : ∀ (x : V4) (l r : List Bool), a ≤ l.count true → b ≤ r.count true →
      word (lF I) (lE I) l (splitLeadingEval I middle *ᵥ word (lF I) (lE I) r x) = 0)
    (x : H) (l r : List Bool) (hl : a ≤ l.count true) (hr : b + 1 ≤ r.count true) :
    word (hF I) (hE I) l (I.eval middle *ᵥ word (hF I) (hE I) r x) = 0 := by
  let S : Submodule ℝ H := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (Fin.last 4)).ker
  let J : Module.End ℝ H := word (hF I) (hE I) l * (I.eval middle).mulVecLin
  have enters : wordSpace (hF I) (hE I) x 1 ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact homogeneous_difference_last_zero I w hw x
  have kills (y : H) (hy : y ∈ S) : wordSpace (hF I) (hE I) y b ≤ J.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    change J (word (hF I) (hE I) w y) = 0
    have yw := homogeneous_difference_on_leading I w y hy
    have ym := homogeneous_context_on_leading I middle _ yw.1
    have yl := homogeneous_difference_on_leading I l _ ym.1
    apply homogeneous_eq_zero yl.1
    rw [yl.2, ym.2, yw.2]
    exact zero (splitFirst y) l w hl hw
  exact wordSpace_le_of_filtration (hF I) (hE I) x enters kills
    (word_mem (hF I) (hE I) x (1 + b) r (by omega))

/-- The coefficient of a pair of masks in the full marked split prefix. -/
def fullSplitCoefficient (I : MatrixInterp 4) (middle suffix : List Sym)
    (l r : List Bool) : ℝ :=
  (I.mat .lmark * bitTerm (I.mat .f) (I.mat .t - I.mat .f) l * I.eval middle *
    bitTerm (I.mat .f) (I.mat .t - I.mat .f) r * I.eval suffix) 0 (Fin.last 4)

private def splitRead (I : MatrixInterp 4) (middle suffix : List Sym) :
    Matrix (Fin 5) (Fin 5) ℝ →+ Matrix (Fin 5) (Fin 5) ℝ →+ ℝ where
  toFun := fun L =>
    { toFun := fun R => (I.mat .lmark * L * I.eval middle * R * I.eval suffix) 0 (Fin.last 4)
      map_zero' := by simp
      map_add' := by intro R R'; simp [Matrix.mul_add, Matrix.add_mul] }
  map_zero' := by ext R; simp
  map_add' := by intro L L'; ext R; simp [Matrix.mul_add, Matrix.add_mul]

/-- Exact two-segment expansion of the original marked scalar. Both marker
matrices and the full affine columns occur inside its coefficient definition. -/
theorem fullSplit_value_expand (I : MatrixInterp 4) (middle suffix : List Sym)
    (p q : List Bool) :
    I.eval ([.lmark] ++ binWord p ++ middle ++ binWord q ++ suffix) 0 (Fin.last 4) =
      ((allMasks p.length).map (fun l => if fitsB l p then
        ((allMasks q.length).map (fun r => if fitsB r q then
          fullSplitCoefficient I middle suffix l r else 0)).sum else 0)).sum := by
  have raw : I.eval ([.lmark] ++ binWord p ++ middle ++ binWord q ++ suffix) 0 (Fin.last 4) =
      splitRead I middle suffix (I.eval (binWord p)) (I.eval (binWord q)) := by
    simp [splitRead, I.eval_append, MatrixInterp.eval, Matrix.mul_assoc]
  rw [raw, eval_binWord, eval_binWord, map_list_sum (splitRead I middle suffix)]
  have sumApply (fs : List (Matrix (Fin 5) (Fin 5) ℝ →+ ℝ)) (x) :
      fs.sum x = (fs.map (fun f => f x)).sum := by
    induction fs with
    | nil => rfl
    | cons f fs ih => simp [ih]
  rw [sumApply]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  by_cases fitl : fitsB l p = true
  · simp only [fitl, if_true, map_list_sum, List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    by_cases fitr : fitsB r q = true
    · simp [fitr, splitRead, fullSplitCoefficient]
    · simp [fitr]
  · simp [fitl]

/-- The homogeneous mixed bound controls the original marked scalar for every
suffix, including the empty binary tail followed by the original right marker. -/
theorem fullSplitCoefficient_zero_of_leading (I : MatrixInterp 4) (middle : List Sym)
    (a b : ℕ)
    (zero : ∀ (x : V4) (l r : List Bool), a ≤ l.count true → b ≤ r.count true →
      word (lF I) (lE I) l (splitLeadingEval I middle *ᵥ word (lF I) (lE I) r x) = 0)
    (suffix : List Sym) (l r : List Bool) (hl : a ≤ l.count true)
    (hr : b + 1 ≤ r.count true) : fullSplitCoefficient I middle suffix l r = 0 := by
  have hz : bitTerm (I.mat .f) (I.mat .t - I.mat .f) l * I.eval middle *
      bitTerm (I.mat .f) (I.mat .t - I.mat .f) r = 0 := by
    apply Matrix.mulVec_injective
    funext x
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← split_word_apply, ← split_word_apply]
    exact homogeneous_split_zero_of_leading I middle a b zero x l r hl hr
  unfold fullSplitCoefficient
  calc
    _ = (I.mat .lmark *
        (bitTerm (I.mat .f) (I.mat .t - I.mat .f) l * I.eval middle *
          bitTerm (I.mat .f) (I.mat .t - I.mat .f) r) * I.eval suffix) 0 (Fin.last 4) := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hz]; simp

/-- The same coefficient vanishes at the sharper leading threshold after
subtracting its empty-tail anchor. -/
theorem fullSplitCoefficient_gap_zero_of_leading (I : MatrixInterp 4) (middle : List Sym)
    (a b : ℕ)
    (zero : ∀ (x : V4) (l r : List Bool), a ≤ l.count true → b ≤ r.count true →
      word (lF I) (lE I) l (splitLeadingEval I middle *ᵥ word (lF I) (lE I) r x) = 0)
    (u v : List Sym) (l r : List Bool) (hl : a ≤ l.count true)
    (hr : b ≤ r.count true) :
    fullSplitCoefficient I middle u l r - fullSplitCoefficient I middle v l r = 0 := by
  let x : H := fun i => I.eval u i (Fin.last 4) - I.eval v i (Fin.last 4)
  have hx : x (Fin.last 4) = 0 := by
    change I.eval u (Fin.last 4) (Fin.last 4) - I.eval v (Fin.last 4) (Fin.last 4) = 0
    rw [I.eval_bottom, I.eval_bottom]
    simp
  have rw' := homogeneous_difference_on_leading I r x hx
  have mw := homogeneous_context_on_leading I middle _ rw'.1
  have lw := homogeneous_difference_on_leading I l _ mw.1
  have vanish : word (hF I) (hE I) l (I.eval middle *ᵥ word (hF I) (hE I) r x) = 0 := by
    apply homogeneous_eq_zero lw.1
    rw [lw.2, mw.2, rw'.2]
    exact zero (splitFirst x) l r hl hr
  have observed := congrArg (fun y : H => (I.mat .lmark *ᵥ y) 0) vanish
  rw [split_word_apply, split_word_apply] at observed
  simp only [Matrix.mulVec_zero, Pi.zero_apply] at observed
  let P := I.mat .lmark * bitTerm (I.mat .f) (I.mat .t - I.mat .f) l *
    I.eval middle * bitTerm (I.mat .f) (I.mat .t - I.mat .f) r
  have scalar : (P *ᵥ x) 0 = 0 := by
    simpa only [P, Matrix.mulVec_mulVec, Matrix.mul_assoc] using observed
  change (P * I.eval u) 0 (Fin.last 4) - (P * I.eval v) 0 (Fin.last 4) = 0
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, x,
    mul_sub, Finset.sum_sub_distrib] using scalar

/-- If two middle contexts agree on the relevant leading mixed word,
their anchored full coefficients agree even with the original affine
columns and markers. -/
theorem fullSplitCoefficient_gap_agrees_of_leading (I : MatrixInterp 4) (m n : List Sym)
    (l r : List Bool)
    (agree : ∀ x : V4, word (lF I) (lE I) l (splitLeadingEval I m *ᵥ word (lF I) (lE I) r x) =
      word (lF I) (lE I) l (splitLeadingEval I n *ᵥ word (lF I) (lE I) r x))
    (u v : List Sym) :
    fullSplitCoefficient I m u l r - fullSplitCoefficient I m v l r =
      fullSplitCoefficient I n u l r - fullSplitCoefficient I n v l r := by
  let x : H := fun i => I.eval u i (Fin.last 4) - I.eval v i (Fin.last 4)
  have hx : x (Fin.last 4) = 0 := by
    change I.eval u (Fin.last 4) (Fin.last 4) - I.eval v (Fin.last 4) (Fin.last 4) = 0
    rw [I.eval_bottom, I.eval_bottom]
    simp
  have rw' := homogeneous_difference_on_leading I r x hx
  have mw := homogeneous_context_on_leading I m _ rw'.1
  have nw := homogeneous_context_on_leading I n _ rw'.1
  have ml := homogeneous_difference_on_leading I l _ mw.1
  have nl := homogeneous_difference_on_leading I l _ nw.1
  have E :
      word (hF I) (hE I) l (I.eval m *ᵥ word (hF I) (hE I) r x) =
        word (hF I) (hE I) l (I.eval n *ᵥ word (hF I) (hE I) r x) := by
    funext i
    refine Fin.lastCases (ml.1.trans nl.1.symm) (fun j => ?_) i
    have eq : splitFirst (word (hF I) (hE I) l (I.eval m *ᵥ word (hF I) (hE I) r x)) =
        splitFirst (word (hF I) (hE I) l (I.eval n *ᵥ word (hF I) (hE I) r x)) := by
      rw [ml.2, nl.2, mw.2, nw.2, rw'.2]
      exact agree (splitFirst x)
    exact congrFun eq j
  have observed := congrArg (fun y : H => (I.mat .lmark *ᵥ y) 0) E
  simp only [split_word_apply] at observed
  let P (middle : List Sym) := I.mat .lmark * bitTerm (I.mat .f) (I.mat .t - I.mat .f) l *
    I.eval middle * bitTerm (I.mat .f) (I.mat .t - I.mat .f) r
  have scalar : (P m *ᵥ x) 0 = (P n *ᵥ x) 0 := by
    simpa only [P, Matrix.mulVec_mulVec, Matrix.mul_assoc] using observed
  change (P m * I.eval u) 0 (Fin.last 4) - (P m * I.eval v) 0 (Fin.last 4) =
    (P n * I.eval u) 0 (Fin.last 4) - (P n * I.eval v) 0 (Fin.last 4)
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, x,
    mul_sub, Finset.sum_sub_distrib] using scalar

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.homogeneous_split_zero_of_leading
#print axioms LogicUnity.Lanes.AstraC4.fullSplitCoefficient_zero_of_leading
#print axioms LogicUnity.Lanes.AstraC4.fullSplitCoefficient_gap_zero_of_leading
#print axioms LogicUnity.Lanes.AstraC4.fullSplit_value_expand
