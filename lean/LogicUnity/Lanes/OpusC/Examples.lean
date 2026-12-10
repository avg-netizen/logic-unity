import LogicUnity.Lanes.OpusC.Normalize

/-!
# LogicUnity.Lanes.OpusC.Examples

Two exact upper triangular interpretations of dimension 2 (states `0, 1, 2`), both weakly
orienting all eleven rules (as matrix equalities, resp. entrywise), first entries `1`.

* `liveEx` — `f = 0 = 1` (identity), `1 = 2 = t = ◁ = E` with
  `E = [[1,1,0],[0,0,0],[0,0,1]]`, `▷ = [[1,0,0],[0,0,1],[0,0,1]]`. At the middle state
  `f₁ = 1 ≠ 0 = t₁` (pattern (B) of `unequal_diag_cases`), and the middle state is live:
  reachable (`◁` has entry `(0,1) = 1`) and co-reachable (`▷` has entry `(1,2) = 1`).
  So weak orientation, triangularity and first entries do **not** force an unequal state
  to be dead: a proof that the unequal case is impossible must use strictness.
* `diagEx` — diagonal matrices with middle entries `f = 0, t = 1, 0 = 0, 1 = 0, 2 = 1`,
  markers `0`. Weakly orienting, `f₁ ≠ t₁` and `2₁ = 1 ≠ 0`: in pattern (A) the digit `2`
  need not vanish on the diagonal.
-/

namespace LogicUnity.Lanes.OpusC

open LogicUnity.TrackC Matrix

/-- The idempotent `E`. -/
def Emat : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 0, 0, 0; 0, 0, 1]

def Rmat : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 0, 1]

theorem Emat_sq : Emat * Emat = Emat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Emat, Matrix.mul_apply, Fin.sum_univ_three]

def liveMat : Sym → Matrix (Fin 3) (Fin 3) ℝ
  | .f => 1
  | .d0 => 1
  | .rmark => Rmat
  | _ => Emat

def liveEx : MatrixInterp 2 where
  mat := liveMat
  nonneg σ i j := by
    cases σ <;> fin_cases i <;> fin_cases j <;>
      simp [liveMat, Emat, Rmat]
  bottom_row σ j := by
    cases σ <;> fin_cases j <;> simp [liveMat, Emat, Rmat, Matrix.one_apply, Fin.last]

theorem liveEx_rules (r : Rule) : liveEx.eval r.lhs = liveEx.eval r.rhs := by
  cases r <;>
    simp [MatrixInterp.eval, Rule.lhs, Rule.rhs, liveEx, liveMat, Emat_sq]

theorem liveEx_weak : liveEx.WeaklyOrients := by
  intro r i j; rw [liveEx_rules r]

theorem liveEx_triangular : liveEx.IsUpperTriangular := by
  intro σ i j hji
  cases σ <;> fin_cases i <;> fin_cases j <;>
    simp_all [liveEx, liveMat, Emat, Rmat]

theorem liveEx_first (σ : Sym) : 1 ≤ liveEx.mat σ 0 0 := by
  cases σ <;> simp [liveEx, liveMat, Emat, Rmat]

theorem liveEx_unequal : liveEx.mat .f 1 1 ≠ liveEx.mat .t 1 1 := by
  simp [liveEx, liveMat, Emat]

theorem liveEx_reach : Reach liveEx 1 :=
  ⟨[.lmark], by simp [MatrixInterp.eval, liveEx, liveMat, Emat]⟩

theorem liveEx_coReach : CoReach liveEx 1 :=
  ⟨[.rmark], by simp [MatrixInterp.eval, liveEx, liveMat, Rmat, Fin.last]⟩

theorem liveEx_reach_norm : Reach (normMarkers liveEx) 1 :=
  ⟨[.lmark], by simp [MatrixInterp.eval, normMarkers, normMat, Kept, liveEx, liveMat, Emat]⟩

theorem liveEx_coReach_norm : CoReach (normMarkers liveEx) 1 :=
  ⟨[.rmark], by simp [MatrixInterp.eval, normMarkers, normMat, Kept, liveEx, liveMat, Rmat, Fin.last]⟩

/-- **Calibration (live unequal state).** An upper triangular interpretation of dimension 2,
first entries `≥ 1`, weakly orienting all rules, with an intermediate state that is live and
has `f ≠ t` on the diagonal. -/
theorem live_unequal_exists :
    ∃ I : MatrixInterp 2, I.IsUpperTriangular ∧ (∀ σ, 1 ≤ I.mat σ 0 0) ∧ I.WeaklyOrients ∧
      I.mat .f 1 1 ≠ I.mat .t 1 1 ∧ Reach I 1 ∧ CoReach I 1 ∧
      Reach (normMarkers I) 1 ∧ CoReach (normMarkers I) 1 :=
  ⟨liveEx, liveEx_triangular, liveEx_first, liveEx_weak, liveEx_unequal, liveEx_reach,
    liveEx_coReach, liveEx_reach_norm, liveEx_coReach_norm⟩

/-! ### Pattern (A) with the digit `2` nonzero on the diagonal -/

def diagMid : Sym → ℝ
  | .t => 1
  | .d2 => 1
  | _ => 0

def diagEx : MatrixInterp 2 where
  mat σ := Matrix.diagonal ![1, diagMid σ, 1]
  nonneg σ i j := by
    cases σ <;> fin_cases i <;> fin_cases j <;> simp [diagMid, Matrix.diagonal]
  bottom_row σ j := by
    cases σ <;> fin_cases j <;> simp [diagMid, Matrix.diagonal, Fin.last]

theorem diagEx_weak : diagEx.WeaklyOrients := by
  intro r i j
  cases r <;> fin_cases i <;> fin_cases j <;>
    simp [MatrixInterp.eval, Rule.lhs, Rule.rhs, diagEx, diagMid, Matrix.diagonal_mul_diagonal]

theorem diagEx_triangular : diagEx.IsUpperTriangular := by
  intro σ i j hji
  exact Matrix.diagonal_apply_ne _ (Fin.ne_of_gt hji)

/-- **Calibration (pattern (A)).** `f₁ = 0 ≠ t₁` and `2₁ = 1`, weakly orienting, upper
triangular, first entries `1`. -/
theorem patternA_two_free :
    ∃ I : MatrixInterp 2, I.IsUpperTriangular ∧ (∀ σ, 1 ≤ I.mat σ 0 0) ∧ I.WeaklyOrients ∧
      I.mat .f 1 1 = 0 ∧ I.mat .t 1 1 = 1 ∧ I.mat .d2 1 1 = 1 :=
  ⟨diagEx, diagEx_triangular, fun σ => by simp [diagEx], diagEx_weak,
    by simp [diagEx, diagMid], by simp [diagEx, diagMid], by simp [diagEx, diagMid]⟩

end LogicUnity.Lanes.OpusC

#print axioms LogicUnity.Lanes.OpusC.live_unequal_exists
#print axioms LogicUnity.Lanes.OpusC.patternA_two_free
