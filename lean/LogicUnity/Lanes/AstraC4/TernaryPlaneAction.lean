import LogicUnity.Lanes.AstraC3.PaddedMoment
import LogicUnity.Lanes.AstraC4.DifferenceSpace
import LogicUnity.Lanes.AstraC4.TernaryImage
import LogicUnity.Lanes.AstraC4.TernarySpectrum

namespace LogicUnity.Lanes.AstraC4

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- On a real plane, the translation's nilpotent part has square zero. -/
theorem translation_sq_zero_dim_two [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 2) {X F A : Module.End ℝ V}
    (hx : IsUnit X) (hf : IsUnit F) (ha : IsUnit A)
    (h2 : X * F = F * X ^ 2) (h3 : X * A = A * X ^ 3) : (X - 1) ^ 2 = 0 := by
  have hu := translation_unipotent_dim_two hdim hx hf ha h2 h3
  have hk := Module.End.ker_pow_eq_ker_pow_finrank_of_le (f := X - 1) (m := 3)
    (by rw [hdim]; decide)
  rw [hdim, hu, LinearMap.ker_zero] at hk
  exact LinearMap.ker_eq_top.mp hk.symm

namespace LinearRadix

variable [FiniteDimensional ℝ V] {F T A B C : Module.End ℝ V}

private theorem plane_translation (rel : LinearRadix F T A B C)
    (hdim : Module.finrank ℝ V = 2) (uf : IsUnit F) (ut : IsUnit T) (ua : IsUnit A) :
    ∃ N : Module.End ℝ V, T - F = F * N ∧ N * N = 0 ∧ N * F = 2 • (F * N) := by
  obtain ⟨f, hf⟩ := uf
  have uf : IsUnit F := hf ▸ f.isUnit
  let X : Module.End ℝ V := ↑(f⁻¹) * T
  have hfx : F * X = T := by rw [← hf]; simp [X, ← mul_assoc]
  have hx : IsUnit X := (f⁻¹).isUnit.mul ut
  obtain ⟨h2, h3⟩ := rel.translation_eq uf ut ua hfx
  let N := X - 1
  have hNN : N * N = 0 := by
    simpa only [N, pow_two] using translation_sq_zero_dim_two hdim hx uf ua h2 h3
  have hX : X = 1 + N := by dsimp [N]; abel
  have hX2 : X ^ 2 = 1 + 2 • N := by
    rw [hX, show (1 + N) ^ 2 = 1 + 2 • N + N * N by noncomm_ring, hNN, add_zero]
  refine ⟨N, ?_, hNN, ?_⟩
  · rw [← hfx, hX, mul_add, mul_one, add_sub_cancel_left]
  · rw [hX2, hX, add_mul, mul_add, one_mul, mul_one, mul_smul_comm] at h2
    exact add_left_cancel h2

omit [FiniteDimensional ℝ V] in
private theorem mul_difference_word_eq_zero {N : Module.End ℝ V}
    (hNN : N * N = 0) (hNF : N * F = 2 • (F * N)) (w : List Bool)
    (hw : 0 < w.count true) : N * DifferenceSpace.word F (F * N) w = 0 := by
  induction w with
  | nil => simp at hw
  | cons b w ih =>
    cases b
    · simp only [DifferenceSpace.word_cons, Bool.false_eq_true, if_false]
      rw [← mul_assoc, hNF, smul_mul_assoc, mul_assoc, ih (by simpa using hw),
        mul_zero, smul_zero]
    · simp only [DifferenceSpace.word_cons, if_true]
      rw [← mul_assoc, ← mul_assoc, hNF, smul_mul_assoc, mul_assoc F, hNN, mul_zero,
        smul_zero, zero_mul]

/-- Every binary difference word with two differences vanishes on the plane. -/
theorem two_differences_zero_dim_two (rel : LinearRadix F T A B C)
    (hdim : Module.finrank ℝ V = 2) (uf : IsUnit F) (ut : IsUnit T) (ua : IsUnit A)
    (w : List Bool) (hw : 2 ≤ w.count true) : DifferenceSpace.word F (T - F) w = 0 := by
  obtain ⟨N, hE, hNN, hNF⟩ := rel.plane_translation hdim uf ut ua
  rw [hE]
  induction w with
  | nil => simp at hw
  | cons b w ih =>
    cases b
    · simp only [DifferenceSpace.word_cons, Bool.false_eq_true, if_false]
      rw [ih (by simpa using hw), mul_zero]
    · have hw' : 0 < w.count true := by
        simp only [List.count_cons_self] at hw
        omega
      simp only [DifferenceSpace.word_cons, if_true]
      rw [mul_assoc, mul_difference_word_eq_zero hNN hNF w hw', mul_zero]

/-- At fixed word length, the binary action is affine in the represented integer. -/
theorem binary_affine_dim_two (rel : LinearRadix F T A B C)
    (hdim : Module.finrank ℝ V = 2) (uf : IsUnit F) (ut : IsUnit T) (ua : IsUnit A) :
    ∃ N : Module.End ℝ V, ∀ w : List Bool,
      DifferenceSpace.word F T w = F ^ w.length * (1 + AstraC3.bitNumber w • N) := by
  obtain ⟨N, hE, hNN, hNF⟩ := rel.plane_translation hdim uf ut ua
  have ht : T = F * (1 + N) := by rw [mul_add, mul_one, ← hE, add_sub_cancel]
  have transport (n : ℕ) : N * F ^ n = (2 ^ n : ℕ) • (F ^ n * N) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ F, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hNF,
        mul_smul_comm, ← mul_assoc, smul_smul, pow_succ]
  have move (n : ℕ) : (1 + N) * F ^ n = F ^ n * (1 + (2 ^ n : ℕ) • N) := by
    rw [add_mul, one_mul, transport, mul_add, mul_one, mul_smul_comm]
  have combine (a b : ℕ) : (1 + a • N) * (1 + b • N) = 1 + (a + b) • N := by
    have cross : (a • N) * (b • N) = 0 := by
      rw [smul_mul_assoc, mul_smul_comm, hNN, smul_zero, smul_zero]
    simp only [add_mul, mul_add, one_mul, mul_one, cross, add_zero, add_nsmul]
    abel
  refine ⟨N, fun w => ?_⟩
  induction w with
  | nil => simp [AstraC3.bitNumber]
  | cons b w ih =>
    cases b
    · simp only [DifferenceSpace.word_cons, Bool.false_eq_true, if_false, AstraC3.bitNumber,
        List.length_cons, zero_add, ih]
      rw [← mul_assoc, ← pow_succ']
    · simp only [DifferenceSpace.word_cons, if_true, AstraC3.bitNumber, List.length_cons, ih]
      rw [ht, mul_assoc F, ← mul_assoc (1 + N), move, mul_assoc (F ^ w.length),
        combine, ← mul_assoc F, ← pow_succ']

end LinearRadix
end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.translation_sq_zero_dim_two
#print axioms LogicUnity.Lanes.AstraC4.LinearRadix.two_differences_zero_dim_two
#print axioms LogicUnity.Lanes.AstraC4.LinearRadix.binary_affine_dim_two
