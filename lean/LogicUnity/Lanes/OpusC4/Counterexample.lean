import LogicUnity.Lanes.OpusC4.Isolate

/-!
# LogicUnity.Lanes.OpusC4.Counterexample

**LU-C-C5 is false as stated** (REFUTED, kernel-checked). An exact upper triangular
interpretation of dimension 3, first entries 1, markers normalized (`◁` only in row 0, `▷`
only in column 3), weakly orienting, in which states 1 and 2 are both of kind (B)
(`t = 1 = 2 = 0 < f = 1`) and both live (entered from 0 in one letter, left to 3 by `▷`).
Isolating state 1 breaks rule `t0` at entry `(0, 2)`: the path `0 →t→ 1 →0→ 2` (weight 4·1)
is what pays for `1(0,0)·t(0,2) = 4` on the right side. (Isolating state 2 instead keeps
weak orientation: checked in exact arithmetic, `lanes/opus/C-isolate/ex_refute_C5.py`.)
-/

namespace LogicUnity.Lanes.OpusC4

open LogicUnity.TrackC Matrix

def cxMat : Sym → Matrix (Fin 4) (Fin 4) ℝ
  | .d0 => !![1, 4, 0, 0; 0, 2, 1, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .d1 => !![1, 4, 4, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .d2 => !![1, 4, 4, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .f => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  | .t => !![1, 4, 4, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .lmark => !![1, 4, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .rmark => !![1, 0, 0, 0; 0, 0, 0, 4; 0, 0, 0, 4; 0, 0, 0, 1]

def cxEx : MatrixInterp 3 where
  mat := cxMat
  nonneg σ i j := by
    cases σ <;> fin_cases i <;> fin_cases j <;> simp [cxMat]
  bottom_row σ j := by
    cases σ <;> fin_cases j <;> simp [cxMat, Fin.last]

theorem cxEx_triangular : cxEx.IsUpperTriangular := by
  intro σ i j hji
  cases σ <;> fin_cases i <;> fin_cases j <;> simp_all [cxEx, cxMat]

theorem cxEx_first (σ : Sym) : cxEx.mat σ 0 0 = 1 := by
  cases σ <;> simp [cxEx, cxMat]

/-- Kind (B) at states 1 and 2. -/
theorem cxEx_kindB (i : Fin 4) (hi : i = 1 ∨ i = 2) :
    cxEx.mat .t i i = 0 ∧ cxEx.mat .d1 i i = 0 ∧ cxEx.mat .d2 i i = 0 ∧
      cxEx.mat .f i i = 1 := by
  rcases hi with rfl | rfl <;> simp [cxEx, cxMat]

theorem cxEx_weak : cxEx.WeaklyOrients := by
  intro r i j
  cases r <;> fin_cases i <;> fin_cases j <;>
    simp [MatrixInterp.eval, Rule.lhs, Rule.rhs, cxEx, cxMat, Matrix.mul_apply,
      Fin.sum_univ_four]

/-- Isolating state 1 breaks rule `t0` at `(0, 2)`. -/
theorem cxEx_isolate_one_fails :
    ¬ (isolate cxEx 1 (by decide)).WeaklyOrients := by
  intro h
  have := h .t0 0 2
  revert this
  simp [MatrixInterp.eval, Rule.lhs, Rule.rhs, isolate, cxEx, cxMat, Matrix.mul_apply,
    Fin.sum_univ_four]

/-- State 1 is live: entered by `t` from 0, left by `▷` to 3. -/
theorem cxEx_one_live : 0 < cxEx.mat .t 0 1 ∧ 0 < cxEx.mat .rmark 1 3 := by
  simp [cxEx, cxMat]

/-- State 2 is live: entered by `t` from 0, left by `▷` to 3. -/
theorem cxEx_two_live : 0 < cxEx.mat .t 0 2 ∧ 0 < cxEx.mat .rmark 2 3 := by
  simp [cxEx, cxMat]

end LogicUnity.Lanes.OpusC4

#print axioms LogicUnity.Lanes.OpusC4.cxEx_triangular
#print axioms LogicUnity.Lanes.OpusC4.cxEx_kindB
#print axioms LogicUnity.Lanes.OpusC4.cxEx_weak
#print axioms LogicUnity.Lanes.OpusC4.cxEx_isolate_one_fails
#print axioms LogicUnity.Lanes.OpusC4.cxEx_one_live
#print axioms LogicUnity.Lanes.OpusC4.cxEx_two_live
