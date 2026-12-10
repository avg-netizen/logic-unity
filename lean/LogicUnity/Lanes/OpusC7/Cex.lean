import LogicUnity.Lanes.OpusC7.NoEdge

/-!
# LogicUnity.Lanes.OpusC7.Cex

**The letter edges `f(1,2)`, `t(1,2)` can survive.** A four-parameter family of exact upper
triangular interpretations of dimension 3 (states `0..3`), first entries `1`, weakly orienting
all eleven rules (as matrix equalities), with all three digits and both markers equal to
`P = E₀₀ + E₃₃`, and

  `f = [[1,0,0,0],[0,a,1,0],[0,0,c,0],[0,0,0,1]]`,
  `t = [[1,0,0,0],[0,b,1,0],[0,0,e,0],[0,0,0,1]]`.

The digits at states 1, 2 are `0`, so state 1 is of kind (A) (`a = 0 < b`), kind (B) with
`0_1 = 0` (`b = 0 < a`) or of equal diagonal with `ζ = 0` (`a = b`), and state 2 of kind (A)
(`c = 0 < e`) or (C) (`c, e > 0`), at will, while `f(1,2) = t(1,2) = 1`. Hence no lemma that
derives `pf = pt = 0` from the hypotheses of `kindA_kindA_digits` (with `2_1 = 2_2 = 0`),
`kindB0_kindA_digits`, `kindB0_kindC_digits`, `equal0_kindC_digits` or `equal0_kindA_digits`
(with `max(c, e) > a`, e.g. `c = e = 2`, `a = b = 1`), plus first entries ≥ 1, can exist.
State 0 is decoupled (`σ(0, j) = 0` for `j ≠ 0`), so state 2 is not reachable here: the
family refutes the local lemma, not the dimension-3 cells.
-/

namespace LogicUnity.Lanes.OpusC7

open LogicUnity.TrackC Matrix

def Pm : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]

def Sm (a c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, a, 1, 0; 0, 0, c, 0; 0, 0, 0, 1]

theorem Pm_mul_Pm : Pm * Pm = Pm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pm, Matrix.mul_apply, Fin.sum_univ_four]

theorem Pm_mul_Sm (a c : ℝ) : Pm * Sm a c = Pm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pm, Sm, Matrix.mul_apply, Fin.sum_univ_four]

theorem Sm_mul_Pm (a c : ℝ) : Sm a c * Pm = Pm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pm, Sm, Matrix.mul_apply, Fin.sum_univ_four]

def cexMat (a b c e : ℝ) : Sym → Matrix (Fin 4) (Fin 4) ℝ
  | .f => Sm a c
  | .t => Sm b e
  | _ => Pm

def cex (a b c e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    MatrixInterp 3 where
  mat := cexMat a b c e
  nonneg σ i j := by
    cases σ <;> fin_cases i <;> fin_cases j <;> simp [cexMat, Pm, Sm, ha, hb, hc, he]
  bottom_row σ j := by
    cases σ <;> fin_cases j <;> simp [cexMat, Pm, Sm, Fin.last]

variable {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)

theorem cex_rules (r : Rule) :
    (cex a b c e ha hb hc he).eval r.lhs = (cex a b c e ha hb hc he).eval r.rhs := by
  cases r <;>
    simp [MatrixInterp.eval, Rule.lhs, Rule.rhs, cex, cexMat, ← Matrix.mul_assoc, Pm_mul_Pm,
      Pm_mul_Sm, Sm_mul_Pm]

theorem cex_weak : (cex a b c e ha hb hc he).WeaklyOrients := by
  intro r i j; rw [cex_rules ha hb hc he r]

theorem cex_triangular : (cex a b c e ha hb hc he).IsUpperTriangular := by
  intro σ i j hji
  cases σ <;> fin_cases i <;> fin_cases j <;> simp_all [cex, cexMat, Pm, Sm]

theorem cex_first : ∀ σ, 1 ≤ (cex a b c e ha hb hc he).mat σ 0 0 := by
  intro σ; cases σ <;> simp [cex, cexMat, Pm, Sm]

/-- The diagonal at states 1, 2 and the surviving letter edges. -/
theorem cex_entries :
    let J := cex a b c e ha hb hc he
    J.mat .f 1 1 = a ∧ J.mat .t 1 1 = b ∧ J.mat .f 2 2 = c ∧ J.mat .t 2 2 = e ∧
    (∀ σ, σ ≠ .f → σ ≠ .t → J.mat σ 1 1 = 0 ∧ J.mat σ 2 2 = 0) ∧
    (∀ σ, σ ≠ .f → σ ≠ .t → J.mat σ 1 2 = 0) ∧
    J.mat .f 1 2 = 1 ∧ J.mat .t 1 2 = 1 ∧
    (∀ σ (j : Fin 4), j ≠ 0 → J.mat σ 0 j = 0) := by
  refine ⟨by simp [cex, cexMat, Sm], by simp [cex, cexMat, Sm], by simp [cex, cexMat, Sm],
    by simp [cex, cexMat, Sm], ?_, ?_, by simp [cex, cexMat, Sm], by simp [cex, cexMat, Sm], ?_⟩
  · intro σ h1 h2; cases σ <;> simp_all [cex, cexMat, Pm]
  · intro σ h1 h2; cases σ <;> simp_all [cex, cexMat, Pm]
  · intro σ j hj
    cases σ <;> fin_cases j <;> simp_all [cex, cexMat, Pm, Sm]

end LogicUnity.Lanes.OpusC7

#print axioms LogicUnity.Lanes.OpusC7.cex_weak
#print axioms LogicUnity.Lanes.OpusC7.cex_triangular
#print axioms LogicUnity.Lanes.OpusC7.cex_first
#print axioms LogicUnity.Lanes.OpusC7.cex_entries
