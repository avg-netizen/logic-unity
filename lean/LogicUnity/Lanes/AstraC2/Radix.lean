import LogicUnity.Lanes.AstraC2.Components
import LogicUnity.Lanes.AstraC.SuffixComparisons
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.NoncommRing

namespace LogicUnity.Lanes.AstraC2

open LogicUnity.TrackC LogicUnity.Lanes.AstraC Matrix

noncomputable section

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The six radix conversions on the linear parts. -/
structure RadixRelations {n : Type*} [Fintype n] (F T A B C : Matrix n n ℝ) : Prop where
  f0 : F * A = A * F
  f1 : F * B = A * T
  f2 : F * C = B * F
  t0 : T * A = B * T
  t1 : T * B = C * F
  t2 : T * C = C * T

theorem radix_components {d : ℕ} (I : MatrixInterp d) (hw : I.WeaklyOrients) :
    let G := componentDigit I
    RadixRelations (G .f) (G .t) (G .d0) (G .d1) (G .d2) := by
  obtain ⟨a,b,c,d,e,f⟩ := component_relations I hw
  exact ⟨a,b,c,d,e,f⟩

section
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {F T A B C : Matrix n n ℝ} (h : RadixRelations F T A B C)

include h in
theorem radix_determinants (hf : F.det ≠ 0) :
    C.det = B.det ∧ (B.det ≠ 0 → T.det = F.det ∧ A.det = B.det) ∧
    (T.det = 0 → B.det = 0) ∧ (B.det = 0 → A.det * T.det = 0) := by
  have h1 := congrArg Matrix.det h.f1
  have h2 := congrArg Matrix.det h.f2
  have h3 := congrArg Matrix.det h.t1
  simp only [Matrix.det_mul] at h1 h2 h3
  have hcb : C.det = B.det := by
    exact mul_left_cancel₀ hf (h2.trans (mul_comm _ _))
  have ht (hn : B.det ≠ 0) : T.det = F.det :=
    mul_right_cancel₀ hn (by rw [h3, hcb, mul_comm])
  exact ⟨hcb, fun hn => ⟨ht hn, mul_right_cancel₀ hf (by rw [← ht hn, ← h1, ht hn, mul_comm])⟩,
    fun hz => by by_contra hn; exact hf ((ht hn).symm.trans hz),
    fun hz => by rw [← h1, hz, mul_zero]⟩

private theorem charpoly_of_intertwiner {P U V : Matrix n n ℝ}
    (hp : P.det ≠ 0) (h : U * P = P * V) : U.charpoly = V.charpoly := by
  have e : U = P * (V * P⁻¹) := by
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hp)]
  rw [e, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp),
    Matrix.mul_one]

include h in
theorem ternary_charpoly (hf : F.det ≠ 0) : B.charpoly = C.charpoly :=
  charpoly_of_intertwiner hf h.f2.symm

include h in
theorem radix_translation (hf : F.det ≠ 0) (hb : B.det ≠ 0) :
    ∃ X : Matrix n n ℝ, X.det ≠ 0 ∧ T = F * X ∧ B = A * X ∧ C = A * X^2 ∧
      X * F = F * X^2 ∧ X * A = A * X^3 := by
  obtain ⟨ht, ha⟩ := (radix_determinants h hf).2.1 hb
  have uf := (Matrix.isUnit_iff_isUnit_det F).2 (isUnit_iff_ne_zero.mpr hf)
  have ut := (Matrix.isUnit_iff_isUnit_det T).2 (isUnit_iff_ne_zero.mpr (ht ▸ hf))
  have ua := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.mpr (ha ▸ hb))
  let X := F⁻¹ * T
  have hx : F * X = T := Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hf)
  have hbx : B = A * X := uf.mul_left_cancel (by rw [h.f1, ← Matrix.mul_assoc, h.f0, Matrix.mul_assoc, hx])
  have hcx : B * X = C := ut.mul_left_cancel (by rw [← Matrix.mul_assoc, h.t1, Matrix.mul_assoc, hx, h.t2])
  have hcx' : C = A * X^2 := by rw [← hcx, hbx, Matrix.mul_assoc, pow_two]
  have hxf : X * F = F * X^2 := ua.mul_left_cancel (by
    rw [← Matrix.mul_assoc, ← hbx, ← h.f2, hcx', ← Matrix.mul_assoc, h.f0, Matrix.mul_assoc])
  have hxa : X * A = A * X^3 := uf.mul_left_cancel (by
    calc F * (X * A) = T * A := by rw [← Matrix.mul_assoc, hx]
         _ = B * T := h.t0
         _ = A * (X * F) * X := by rw [hbx, ← hx]; simp only [Matrix.mul_assoc]
         _ = F * (A * X^3) := by rw [hxf, ← Matrix.mul_assoc A, ← h.f0, pow_succ X 2]; simp only [Matrix.mul_assoc])
  refine ⟨X, ?_, hx.symm, hbx, hcx', hxf, hxa⟩
  have hd := congrArg Matrix.det hx
  rw [Matrix.det_mul, ht] at hd
  exact fun hz => hf (by simpa [hz] using hd.symm)

end

theorem leading_det_three (I : MatrixInterp 3) (a : Sym) :
    (leading I a).det = determinant3 (I.mat a) := by
  rw [Matrix.det_fin_three]
  simp [leading, determinant3, Fin.castSucc]; ring

theorem component_det {d : ℕ} (I : MatrixInterp d) {a : Sym} (ha : IsDigit a) :
    (componentDigit I a).det = (leading I a).det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, componentDigit_charpoly I ha, ← Matrix.det_eq_sign_charpoly_coeff]

/-- Even for reducible digit supports, a strict interpretation has isospectral
ternary digits 1 and 2. If either is nonsingular all five digits are nonsingular. -/
theorem strict_digit_spectra (I : MatrixInterp 3) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r} (hs : I.StrictlyOrients r) :
    let G := leading I
    (G .d1).charpoly = (G .d2).charpoly ∧ (G .d2).det = (G .d1).det ∧
    ((G .d1).det ≠ 0 → (G .t).det = (G .f).det ∧ (G .d0).det = (G .d1).det) ∧
    ((G .t).det = 0 → (G .d1).det = 0) ∧
    ((G .d1).det = 0 → (G .d0).det * (G .t).det = 0) := by
  have hf : (componentDigit I .f).det ≠ 0 := by
    rw [component_det I (a := .f) trivial, leading_det_three]
    exact (dim3_strict_residual I h00 hw hs).2.ne
  have p := ternary_charpoly (radix_components I hw) hf
  have q := radix_determinants (radix_components I hw) hf
  simpa only [componentDigit_charpoly I (a := .d1) trivial, componentDigit_charpoly I (a := .d2) trivial,
    component_det I (a := .f) trivial, component_det I (a := .t) trivial, component_det I (a := .d0) trivial,
    component_det I (a := .d1) trivial, component_det I (a := .d2) trivial] using And.intro p q

end
end LogicUnity.Lanes.AstraC2

#print axioms LogicUnity.Lanes.AstraC2.radix_translation
#print axioms LogicUnity.Lanes.AstraC2.ternary_charpoly
#print axioms LogicUnity.Lanes.AstraC2.strict_digit_spectra
