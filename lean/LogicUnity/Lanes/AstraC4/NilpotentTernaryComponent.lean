import LogicUnity.Lanes.AstraC4.ComponentRestriction
import LogicUnity.Lanes.AstraC4.TernaryKernel

/-! A rank-two ternary digit on an actual three-state support component
cannot send its image plane into its kernel. -/

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module

noncomputable section

/-- A nonnegative nilpotent matrix on a nonempty index type has a zero column. -/
theorem nonnegative_nilpotent_zero_column {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (hn : IsNilpotent M.mulVecLin) : ∃ j, ∀ i, M i j = 0 := by
  by_contra h
  push Not at h
  have step (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hp : ∃ j, 0 < v j) :
      (∀ i, 0 ≤ (M *ᵥ v) i) ∧ ∃ i, 0 < (M *ᵥ v) i := by
    have nn (i j : ι) : 0 ≤ M i j * v j := mul_nonneg (hM i j) (hv j)
    obtain ⟨j, hj⟩ := hp
    obtain ⟨i, hi⟩ := h j
    refine ⟨fun k => Finset.sum_nonneg fun l _ => nn k l, ⟨i, ?_⟩⟩
    change 0 < ∑ k, M i k * v k
    exact (mul_pos ((hM i j).lt_of_ne hi.symm) hj).trans_le
      (Finset.single_le_sum (fun k _ => nn i k) (Finset.mem_univ j))
  have iter (k : ℕ) :
      (∀ i, 0 ≤ ((M.mulVecLin ^ k) 1) i) ∧ ∃ i, 0 < ((M.mulVecLin ^ k) 1) i := by
    induction k with
    | zero =>
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨fun j => zero_le_one, ⟨i, zero_lt_one⟩⟩
    | succ k ih =>
      rw [pow_succ']
      exact step _ ih.1 ih.2
  obtain ⟨k, hk⟩ := hn
  simpa [hk] using (iter k).2

/-- Within a support component, an off-diagonal entry in a column of some
digit must be nonzero as soon as the component has at least two coordinates. -/
private theorem component_not_isolated_column (I : MatrixInterp 4) (o : Fin 4)
    {n : ℕ} (e : Fin n ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    {i j : Fin n} (hij : i ≠ j)
    (hz : ∀ a, IsDigit a → ∀ l, l ≠ j → componentMinor I e a l j = 0) : False := by
  have ci (l : Fin n) : InClass I o (e l) := (hc _).mpr ⟨l, rfl⟩
  have rTo := returns_trans I (ci i).1 (ci j).2
  obtain ⟨k, hk⟩ := rTo
  have off : (e i).castSucc ≠ (e j).castSucc :=
    fun h => hij (e.injective (Fin.castSucc_injective _ h))
  induction k with
  | zero =>
    simp [Matrix.one_apply_ne off] at hk
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at hk
    have hterm : ∃ b, 0 < (digitSum I ^ k) (e i).castSucc b * digitSum I b (e j).castSucc := by
      by_contra! h
      exact (not_lt_of_ge (Finset.sum_nonpos fun l _ => h l)) hk
    obtain ⟨b, hb⟩ := hterm
    have db : ∀ a, I.mat a (Fin.last 4) (e j).castSucc = 0 := fun a =>
      (I.bottom_row a _).trans (if_neg (Fin.castSucc_ne_last _))
    revert hb
    refine Fin.lastCases ?_ (fun l => ?_) b
    · intro hLast
      have dz : digitSum I (Fin.last 4) (e j).castSucc = 0 := by
        simp only [digitSum, binarySum, ternarySum, Matrix.add_apply, db, add_zero]
      rw [dz, mul_zero] at hLast
      exact (lt_irrefl 0) hLast
    · intro hl
      have hn (a : Sym) := I.nonneg a l.castSucc (e j).castSucc
      have dl : 0 ≤ digitSum I l.castSucc (e j).castSucc := by
        simp only [digitSum, binarySum, ternarySum, Matrix.add_apply]
        exact add_nonneg (add_nonneg (hn .f) (hn .t))
          (add_nonneg (add_nonneg (hn .d0) (hn .d1)) (hn .d2))
      have hp := (mul_pos_iff.mp hl).resolve_right (fun h => (not_lt_of_ge dl) h.2)
      have lo := returns_trans I (show returnsTo I l (e j) from ⟨1, by simpa using hp.2⟩) (ci j).1
      have ol := returns_trans I (ci i).2 (show returnsTo I (e i) l from ⟨k, hp.1⟩)
      obtain ⟨m, rfl⟩ := (hc l).mp ⟨lo, ol⟩
      by_cases hm : m = j
      · exact ih (by simpa only [hm] using hp.1)
      · have z (a : Sym) (ha : IsDigit a) : I.mat a (e m).castSucc (e j).castSucc = 0 :=
          hz a ha m hm
        simpa [digitSum, binarySum, ternarySum, z .f trivial, z .t trivial,
          z .d0 trivial, z .d1 trivial, z .d2 trivial] using hp.2

/-- For three actual support coordinates and invertible binary digits, a rank-two
ternary zero cannot send its image plane into its kernel line. -/
theorem component_ternary_image_not_le_kernel (I : MatrixInterp 4) (o : Fin 4)
    (e : Fin 3 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (hw : I.WeaklyOrients)
    (bf : Function.Bijective (componentMinor I e .f).mulVecLin)
    (bt : Function.Bijective (componentMinor I e .t).mulVecLin)
    (hA : (componentMinor I e .d0).rank = 2) :
    let A := (componentMinor I e .d0).mulVecLin
    ¬ A.range.map A ≤ A.ker := by
  let D := fun a => (componentMinor I e a).mulVecLin
  let A := D .d0
  change ¬ A.range.map A ≤ A.ker
  intro h
  have hn : IsNilpotent A := by
    refine ⟨3, LinearMap.ext fun x => ?_⟩
    change A (A (A x)) = 0
    exact h (Submodule.mem_map_of_mem (LinearMap.mem_range_self A x))
  obtain ⟨j, hj⟩ := nonnegative_nilpotent_zero_column (componentMinor I e .d0)
    (fun i j => I.nonneg .d0 (e i).castSucc (e j).castSucc) hn
  let u : Fin 3 → ℝ := Pi.single j 1
  have hu : u ≠ 0 := by
    intro hz
    have hh := congrFun hz j
    simp [u] at hh
  have hmu (a : Sym) (i : Fin 3) : D a u i = componentMinor I e a i j := by
    change ((componentMinor I e a) *ᵥ Pi.single j 1) i = _
    simp
  have huk : u ∈ A.ker := by
    change D .d0 u = 0
    funext i
    exact (hmu .d0 i).trans (hj i)
  have rel : LinearRadix (D .f) (D .t) A (D .d1) (D .d2) :=
    componentMinor_linearRadix I o e hc hw
  have dim : finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  obtain ⟨dl, kb, kc, fl, tl, _, _, _, _⟩ := ternary_kernel_geometry dim rel bf bt hA
  have line : Submodule.span ℝ {u} = A.ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (by simpa using huk)
    · rw [finrank_span_singleton hu, dl]
  have inv (a : Sym) (ha : IsDigit a) : D a u ∈ A.ker := by
    cases a with
    | f => exact fl ▸ Submodule.mem_map_of_mem huk
    | t => exact tl ▸ Submodule.mem_map_of_mem huk
    | d0 => rw [show D .d0 u = 0 from huk]; exact A.ker.zero_mem
    | d1 =>
      have hx : u ∈ (D .d1).ker := kb.symm ▸ huk
      rw [LinearMap.mem_ker.mp hx]
      exact A.ker.zero_mem
    | d2 =>
      have hx : u ∈ (D .d2).ker := kc.symm ▸ huk
      rw [LinearMap.mem_ker.mp hx]
      exact A.ker.zero_mem
    | lmark | rmark => exact ha.elim
  have hz (a : Sym) (ha : IsDigit a) (l : Fin 3) (hl : l ≠ j) :
      componentMinor I e a l j = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (line.symm ▸ inv a ha)
    rw [← hmu, ← hc]
    simp [u, Pi.single_eq_of_ne hl]
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ j := exists_ne j
  exact component_not_isolated_column I o e hc hi hz

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.nonnegative_nilpotent_zero_column
#print axioms LogicUnity.Lanes.AstraC4.component_ternary_image_not_le_kernel
