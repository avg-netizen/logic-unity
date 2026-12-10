import LogicUnity.Lanes.OpusC6.TopIsolate

/-!
# LogicUnity.Lanes.OpusC6.RowExample

The row-by-row comparison `throughTop lhs a ≤ throughTop rhs a` (hypothesis of
`top_WS_of_through`) is strictly stronger than (W)+(S) at rows `a ≥ 1`: an exact dimension-3
example (upper triangular, first entries 1, markers normalized, weakly orienting, top state 2
of kind (B) with `f₂ = 0₂ = 1`) where rule `fR` at row 1 loses `f(1,2)·▷(2,3) = 1` through
state 2 and its rhs loses nothing, yet isolating state 2 keeps weak orientation and every
`(0,3)` gap. States 1, 2 are NOT reachable from 0 here (row 0 is `e₀` for every letter), so
this does not touch LU-C-C5′ itself — only the row-wise sufficient condition.
-/

namespace LogicUnity.Lanes.OpusC6

open LogicUnity.TrackC LogicUnity.Lanes.OpusC4 Matrix

def pxMat : Sym → Matrix (Fin 4) (Fin 4) ℝ
  | .d0 => !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1]
  | .d1 => !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 1]
  | .d2 => !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 1]
  | .f => !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 1, 1; 0, 0, 0, 1]
  | .t => !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 1]
  | .lmark => !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .rmark => !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 1]

def pxEx : MatrixInterp 3 where
  mat := pxMat
  nonneg σ i j := by
    cases σ <;> fin_cases i <;> fin_cases j <;> simp [pxMat]
  bottom_row σ j := by
    cases σ <;> fin_cases j <;> simp [pxMat, Fin.last]

theorem pxEx_triangular : pxEx.IsUpperTriangular := by
  intro σ i j hji
  cases σ <;> fin_cases i <;> fin_cases j <;> simp_all [pxEx, pxMat]

theorem pxEx_first (σ : Sym) : pxEx.mat σ 0 0 = 1 := by
  cases σ <;> simp [pxEx, pxMat]

theorem pxEx_kindB : pxEx.mat .t 2 2 = 0 ∧ pxEx.mat .d1 2 2 = 0 ∧ pxEx.mat .d2 2 2 = 0 ∧
    pxEx.mat .f 2 2 = 1 := by
  simp [pxEx, pxMat]

theorem pxEx_weak : pxEx.WeaklyOrients := by
  intro r i j
  cases r <;> fin_cases i <;> fin_cases j <;>
    simp [MatrixInterp.eval, Rule.lhs, Rule.rhs, pxEx, pxMat, Matrix.mul_apply,
      Fin.sum_univ_four]

theorem pxEx_isolate_weak : (isolate pxEx 2 (by decide)).WeaklyOrients := by
  intro r i j
  cases r <;> fin_cases i <;> fin_cases j <;>
    simp [MatrixInterp.eval, Rule.lhs, Rule.rhs, isolate, pxEx, pxMat, Matrix.mul_apply,
      Fin.sum_univ_four]

/-- The row-1 comparison fails for `fR`: lhs loses 1 through state 2, rhs loses 0. -/
theorem pxEx_row1_fails :
    throughTop pxEx 2 (by decide) Rule.fR.rhs 1 < throughTop pxEx 2 (by decide) Rule.fR.lhs 1 := by
  simp [throughTop, MatrixInterp.eval, Rule.lhs, Rule.rhs, isolate, pxEx, pxMat,
    Matrix.mul_apply, Fin.sum_univ_four, Fin.last]

end LogicUnity.Lanes.OpusC6

#print axioms LogicUnity.Lanes.OpusC6.pxEx_triangular
#print axioms LogicUnity.Lanes.OpusC6.pxEx_first
#print axioms LogicUnity.Lanes.OpusC6.pxEx_kindB
#print axioms LogicUnity.Lanes.OpusC6.pxEx_weak
#print axioms LogicUnity.Lanes.OpusC6.pxEx_isolate_weak
#print axioms LogicUnity.Lanes.OpusC6.pxEx_row1_fails
