import LogicUnity.Lanes.AstraC4.SingularBinaryPlane
import LogicUnity.Lanes.AstraC4.TwoStateSingularClassification
import LogicUnity.Lanes.AstraC4.NilpotentTernaryComponent

/-! Both singular binaries are impossible on a persistent two-state support
component. Their common rank-one action and the complementary trit pads
force one actual support coordinate to have no entering column edge. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module

private theorem positive_diagonal_of_singular_square
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hn : ∀ i j, 0 ≤ M i j)
    (hd : M.det = 0) (hsq : M * M ≠ 0) : ∃ i, 0 < M i i := by
  by_contra! h
  have d0 := le_antisymm (h 0) (hn 0 0)
  have d1 := le_antisymm (h 1) (hn 1 1)
  have ab : M 0 1 * M 1 0 = 0 := by simpa [Matrix.det_fin_two,d0,d1] using hd
  have ba : M 1 0 * M 0 1 = 0 := by simpa only [mul_comm] using ab
  apply hsq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,d0,d1,ab,ba]

private theorem factor_zero_at_pos {P Q : Matrix (Fin 2) (Fin 2) ℝ}
    (pn : ∀ i j, 0 ≤ P i j) (qn : ∀ i j, 0 ≤ Q i j)
    (z : P * Q = 0) (i j k : Fin 2) : P i k * Q k j = 0 := by
  have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X i j) z
  exact le_antisymm
    ((Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => mul_nonneg (pn i l) (qn l j))
      (Finset.mem_univ k)).trans (by simpa [Matrix.mul_apply] using h.le))
    (mul_nonneg (pn i k) (qn k j))

/-- Any persistent two-state support component in a strict orientation has
at least one invertible binary action. No placement of the component is
required, and there is no finite-route hypothesis. -/
theorem no_persistent_twoState_both_binary_singular (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) (o : Fin 4) (e : Fin 2 ↪ Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det = 0)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) : False := by
  let Q := componentMinor I e
  let D := fun a => (Q a).mulVecLin
  have nn (a : Sym) (i j : Fin 2) : 0 ≤ Q a i j := I.nonneg a (e i).castSucc (e j).castSucc
  have hb := strict_persistent_twoState_middle_singular I hw h00 hs o e hc persistent
  have sing := Or.inl hf (b := (localDigit I o .t).det = 0)
  obtain ⟨ft,fb,pb,pa,pc,_,_⟩ := twoState_singular_binary_padding I hw h00 hs o e hc hb sing
  obtain ⟨rf,_,split⟩ := twoState_strict_singular_f_split I hw h00 hs o e hc hf
  have en : D .t ≠ D .f :=
    (twoState_singular_binary_persistent_iff I hw h00 hs o e hc hb sing).mp persistent
  have nonzero {a : Sym} (hd : IsDigit a) : D a ≠ 0 := by
    intro z
    have lo := twoState_strict_minor_rank_ge_one I o e hc hw h00 hs hd
    change 1 ≤ finrank ℝ (D a).range at lo
    simp [z] at lo
  have det {s : Sym} (u : (localDigit I o s).det = 0) : (Q s).det = 0 :=
    (twoState_local_det_minor I o e hc s).symm.trans u
  have bt : ¬ IsUnit (D .t) := by
    intro unit
    have m := Matrix.mulVec_injective_iff_isUnit.mp ((Module.End.isUnit_iff _).mp unit).1
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp m) (det ht)
  obtain ⟨⟨c,cn,scale⟩,bsq⟩ := both_singular_plane_difference_scale
    (by simp) rf split ft fb bt (nonzero trivial) (nonzero trivial) en pb
  have emit {a : Sym} (p : TwoSidedPad (D .t - D .f) (D a)) : D .f * D a = 0 := by
    apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun p.1 x
    rw [scale] at h
    change c • (D .f * D a) x = 0 at h
    exact (smul_eq_zero.mp h).resolve_left cn
  have from_end {a b : Sym} (h : D a * D b = 0) : Q a * Q b = 0 := by
    have h' : (Q a * Q b).mulVecLin = 0 := by
      rw [Matrix.mulVecLin_mul]
      exact h
    apply Matrix.mulVec_injective
    funext x
    simpa only [Matrix.mulVecLin_apply,Matrix.zero_mulVec,LinearMap.zero_apply] using
      LinearMap.congr_fun h' x
  have fB : Q .f * Q .d1 = 0 := from_end (emit pb)
  have tB : Q .t * Q .d1 = 0 := from_end (by
    have h := pb.1
    rw [sub_mul, emit pb, sub_zero] at h
    exact h)
  obtain ⟨j,bj⟩ := positive_diagonal_of_singular_square (Q .d1) (nn .d1) (det hb)
    (fun z => bsq (by
      have hz := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.mulVecLin) z
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_zero] at hz
      exact hz))
  obtain ⟨i,fi⟩ := positive_diagonal_of_singular_square (Q .f) (nn .f) (det hf)
    (twoState_strict_f_square_ne_zero I hw h00 hs o e hc)
  have fColumn (l : Fin 2) : Q .f l j = 0 :=
    (mul_eq_zero.mp (factor_zero_at_pos (nn .f) (nn .d1) fB l j j)).resolve_right bj.ne'
  have tColumn (l : Fin 2) : Q .t l j = 0 :=
    (mul_eq_zero.mp (factor_zero_at_pos (nn .t) (nn .d1) tB l j j)).resolve_right bj.ne'
  have ij : i ≠ j := by
    intro h
    subst i
    exact fi.ne' (fColumn j)
  have tritColumn {a : Sym} (p : TwoSidedPad (D .t - D .f) (D a)) : Q a i j = 0 :=
    (mul_eq_zero.mp (factor_zero_at_pos (nn .f) (nn a) (from_end (emit p)) i j i)).resolve_left fi.ne'
  apply component_not_isolated_column I o e hc ij
  intro a ha l lj
  have li : l = i := by fin_cases l <;> fin_cases i <;> fin_cases j <;> simp_all
  subst l
  cases a with
  | f => exact fColumn i
  | t => exact tColumn i
  | d0 => exact tritColumn (pa hf)
  | d1 => exact tritColumn pb
  | d2 => exact tritColumn (pc ht)
  | lmark | rmark => exact ha.elim

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_persistent_twoState_both_binary_singular
