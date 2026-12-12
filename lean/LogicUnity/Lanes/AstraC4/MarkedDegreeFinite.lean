import LogicUnity.Lanes.AstraC4.DifferenceSpace
import LogicUnity.TrackC.ProofsBitMoments4
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Finite marked degree for the Collatz matrix interface

This adapter identifies the marked word coefficients of `DifferenceSpace` with
`MatrixInterp.coef`, including both marker matrices and all affine coordinates.
In homogeneous dimension `d + 1`, every finite marked bit degree is at most `d`.
The inherited degree-four certificate therefore forces every strict
dimension-four interpretation to have infinite marked bit degree.
-/

namespace LogicUnity.Lanes.AstraC4

open Matrix LogicUnity.TrackC

variable {d : ℕ}

/-- The first row of the complete left-marker matrix, as a linear functional. -/
def leftMarkerFunctional (I : MatrixInterp d) : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj 0).comp (I.mat .lmark).mulVecLin

/-- The last column of the complete right-marker matrix. -/
def rightMarkerColumn (I : MatrixInterp d) : Fin (d + 1) → ℝ :=
  fun j => I.mat .rmark j (Fin.last d)

/-- The endomorphism word and the repository matrix word agree on vectors. -/
theorem difference_word_apply {n : ℕ}
    (F E : Matrix (Fin n) (Fin n) ℝ) (m : List Bool) (v : Fin n → ℝ) :
    DifferenceSpace.word F.mulVecLin E.mulVecLin m v = bitTerm F E m *ᵥ v := by
  induction m with
  | nil => simp [DifferenceSpace.word, bitTerm]
  | cons b m ih =>
    cases b <;>
      simp [DifferenceSpace.word_cons, bitTerm, Module.End.mul_apply, ih,
        Matrix.mulVec_mulVec]

/-- Exact equality of the two marked coefficients, with the original markers. -/
theorem marked_word_eq_coef (I : MatrixInterp d) (m : List Bool) :
    leftMarkerFunctional I
      (DifferenceSpace.word (I.mat .f).mulVecLin (I.mat .t - I.mat .f).mulVecLin
        m (rightMarkerColumn I)) = I.coef m := by
  rw [difference_word_apply]
  change (I.mat .lmark *ᵥ
    (bitTerm (I.mat .f) (I.mat .t - I.mat .f) m *ᵥ rightMarkerColumn I)) 0 =
    (I.mat .lmark * bitTerm (I.mat .f) (I.mat .t - I.mat .f) m * I.mat .rmark)
      0 (Fin.last d)
  rw [Matrix.mulVec_mulVec]
  rfl

/-- The generic marked-degree predicate is precisely `BitDegree`. -/
theorem degreeLE_iff_bitDegree (I : MatrixInterp d) (D : ℕ) :
    DifferenceSpace.DegreeLE (I.mat .f).mulVecLin (I.mat .t - I.mat .f).mulVecLin
      (leftMarkerFunctional I) (rightMarkerColumn I) D ↔ BitDegree I D := by
  unfold DifferenceSpace.DegreeLE BitDegree
  simp only [marked_word_eq_coef]

/-- C-R24 in the repository interface: a finite marked bit degree can never
exceed the original affine dimension `d`. -/
theorem finite_bitDegree_iff (I : MatrixInterp d) :
    (∃ D : ℕ, BitDegree I D) ↔ BitDegree I d := by
  have hrank : Module.finrank ℝ (Fin (d + 1) → ℝ) = d + 1 := by simp
  have hdim : 0 < Module.finrank ℝ (Fin (d + 1) → ℝ) := by simp
  have h := DifferenceSpace.finite_degree_iff
    (I.mat .f).mulVecLin (I.mat .t - I.mat .f).mulVecLin
    (leftMarkerFunctional I) (rightMarkerColumn I) hdim
  simpa only [hrank, Nat.add_sub_cancel, degreeLE_iff_bitDegree] using h

/-- Finite marked degree excludes strictness in every dimension at most four. -/
theorem no_strict_of_finite_bitDegree (I : MatrixInterp d) (hd : d ≤ 4)
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hdeg : ∃ D : ℕ, BitDegree I D) : ∀ r : Rule, ¬ I.StrictlyOrients r :=
  Moments4.no_strict_of_bitDegree4 I hw h00 (((finite_bitDegree_iff I).mp hdeg).mono hd)

/-- Every strict dimension-four interpretation has infinite marked bit degree. -/
theorem strict_dim4_infinite_bitDegree (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) : ¬ ∃ D : ℕ, BitDegree I D := by
  intro hdeg
  exact no_strict_of_finite_bitDegree I (by decide) hw h00 hdeg r hs

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.difference_word_apply
#print axioms LogicUnity.Lanes.AstraC4.marked_word_eq_coef
#print axioms LogicUnity.Lanes.AstraC4.degreeLE_iff_bitDegree
#print axioms LogicUnity.Lanes.AstraC4.finite_bitDegree_iff
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_finite_bitDegree
#print axioms LogicUnity.Lanes.AstraC4.strict_dim4_infinite_bitDegree
