import LogicUnity.Lanes.AstraC.SuffixComparisons

namespace LogicUnity.Lanes.AstraC

open LogicUnity.TrackC Matrix
noncomputable section

private def digits : Mat4 :=
  !![1,0,0,0; 0,0,1/2,0; 0,2,0,0; 0,0,0,1]
private def leftMarker : Mat4 :=
  !![1,2,1,0; 0,0,0,0; 0,0,0,0; 0,0,0,1]
private def rightMarker : Mat4 :=
  !![1,0,0,0; 0,0,0,1; 0,0,0,2; 0,0,0,1]

private def exampleMat : Sym → Mat4
  | .lmark => leftMarker
  | .rmark => rightMarker
  | _ => digits

def negativeExample : MatrixInterp 3 where
  mat := exampleMat
  nonneg σ i j := by
    cases σ <;> fin_cases i <;> fin_cases j <;> norm_num [exampleMat, digits, leftMarker, rightMarker]
  bottom_row σ j := by
    cases σ <;> fin_cases j <;> norm_num [exampleMat, digits, leftMarker, rightMarker, Fin.last, Fin.ext_iff]

private theorem left_fixed : leftMarker * digits = leftMarker := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [digits, leftMarker, Matrix.mul_apply, Fin.sum_univ_four]

private theorem right_fixed : digits * rightMarker = rightMarker := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [digits, rightMarker, Matrix.mul_apply, Fin.sum_univ_four]

theorem negative_example_equal (r : Rule) :
    negativeExample.eval r.lhs = negativeExample.eval r.rhs := by
  cases r <;> simp [Rule.lhs, Rule.rhs, MatrixInterp.eval, negativeExample, exampleMat,
    ← Matrix.mul_assoc, left_fixed, right_fixed]

/-- The remaining two strict coefficient inequalities are consistent with weak
orientation and with positive access from the left and exit to the right at both
intermediate states. All rule matrices in this example agree with their reducts. -/
theorem negative_example :
    (∀ σ, 1 ≤ negativeExample.mat σ 0 0) ∧ negativeExample.WeaklyOrients ∧
    minors3 (negativeExample.mat .f) = -1 ∧ determinant3 (negativeExample.mat .f) = -1 ∧
    0 < negativeExample.mat .lmark 0 1 ∧ 0 < negativeExample.mat .lmark 0 2 ∧
    0 < negativeExample.mat .rmark 1 3 ∧ 0 < negativeExample.mat .rmark 2 3 := by
  refine ⟨?_, fun r => (negative_example_equal r) ▸ matGE_refl _, ?_⟩
  · intro σ
    cases σ <;> norm_num [negativeExample, exampleMat, digits, leftMarker, rightMarker]
  · simp [negativeExample, exampleMat, digits, leftMarker, rightMarker, minors3, determinant3]

end
end LogicUnity.Lanes.AstraC

#print axioms LogicUnity.Lanes.AstraC.negative_example_equal
#print axioms LogicUnity.Lanes.AstraC.negative_example
