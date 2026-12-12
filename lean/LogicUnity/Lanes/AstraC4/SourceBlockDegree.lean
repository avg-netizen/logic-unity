import LogicUnity.Lanes.AstraC4.LeadingDifferenceDegree
import LogicUnity.Lanes.AstraC4.SourceSingleton
import LogicUnity.Lanes.AstraC4.SourceBlockRegular
import LogicUnity.Lanes.AstraC4.SourceComponentRanks

/-! A source singleton and its complementary component in real dimension four. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

private def eraseCoordinate (s : Fin 4) : V4 →ₗ[ℝ] V4 :=
  LinearMap.pi fun i => if i = s then 0 else LinearMap.proj i

private theorem eraseCoordinate_apply (s : Fin 4) (x : V4) (i : Fin 4) :
    eraseCoordinate s x i = if i = s then 0 else x i := by
  by_cases h : i = s <;> simp [eraseCoordinate,h]

private theorem erase_source_action (I : MatrixInterp 4) (s o : Fin 4)
    (source : SourceSingleton I s) (hclass : ∀ i, InClass I o i ↔ i ≠ s)
    (a : Sym) (ha : IsDigit a) (x : V4) :
    eraseCoordinate s (leading I a *ᵥ x) = localDigit I o a *ᵥ eraseCoordinate s x := by
  classical
  funext i
  rw [eraseCoordinate_apply]
  by_cases hi : i = s
  · subst i
    have notClass : ¬ InClass I o s := fun h => hclass s |>.mp h |>.elim rfl
    have row (j : Fin 4) : localDigit I o a s j = (1 : Block) s j := by
      simp [localDigit,localBlock,notClass]
    simp only [if_true,Matrix.mulVec,dotProduct,row]
    rw [← dotProduct, ← Matrix.mulVec, Matrix.one_mulVec, eraseCoordinate_apply, if_pos rfl]
  · have inside := (hclass i).mpr hi
    simp only [if_neg hi,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = s
    · subst j
      simp [source a ha i hi,eraseCoordinate_apply]
    · simp [localDigit,localBlock,inside,(hclass j).mpr hj,eraseCoordinate_apply,hj]

private theorem source_difference_zero (I : MatrixInterp 4) (s : Fin 4)
    (source : SourceSingleton I s) (diag : leading I .t s s = leading I .f s s)
    (x : V4) (hx : x ∈ (eraseCoordinate s).ker) :
    (leading I .t - leading I .f) *ᵥ x = 0 := by
  funext i
  change ∑ j, (leading I .t i j - leading I .f i j) * x j = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = s
  · subst j
    by_cases hi : i = s
    · subst i; rw [diag,sub_self,zero_mul]
    · rw [source .t trivial i hi,source .f trivial i hi,sub_self,zero_mul]
  · have h := congrFun (LinearMap.mem_ker.mp hx) j
    simp only [eraseCoordinate_apply,if_neg hj,Pi.zero_apply] at h
    rw [h,mul_zero]

/-- A source singleton with matching binary scalars adds at most one
leading difference to the bound for its complementary component. -/
theorem leading_word_zero_of_source_component (I : MatrixInterp 4) (s o : Fin 4)
    (source : SourceSingleton I s) (hclass : ∀ i, InClass I o i ↔ i ≠ s)
    (diag : leading I .t s s = leading I .f s s) (k : ℕ)
    (localZero : ∀ w : List Bool, k ≤ w.count true →
      word (localDigit I o .f).mulVecLin (localDigit I o .t - localDigit I o .f).mulVecLin w = 0)
    (w : List Bool) (hw : k+1 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w = 0 := by
  let F := (leading I .f).mulVecLin
  let E := (leading I .t - leading I .f).mulVecLin
  let f := (localDigit I o .f).mulVecLin
  let e := (localDigit I o .t - localDigit I o .f).mulVecLin
  let J := eraseCoordinate s
  have hF (x) : J (F x) = f (J x) := erase_source_action I s o source hclass .f trivial x
  have hE (x) : J (E x) = e (J x) := by
    change eraseCoordinate s ((leading I .t - leading I .f) *ᵥ x) =
      (localDigit I o .t - localDigit I o .f) *ᵥ eraseCoordinate s x
    rw [Matrix.sub_mulVec,map_sub,erase_source_action I s o source hclass .t trivial x,
      erase_source_action I s o source hclass .f trivial x,Matrix.sub_mulVec]
  have intertwines := word_intertwines F E f e J hF hE
  have enters (x) (v : List Bool) (hv : k ≤ v.count true) : word F E v x ∈ J.ker := by
    apply LinearMap.mem_ker.mpr
    rw [intertwines,localZero v hv,LinearMap.zero_apply]
  have kills (x) (hx : x ∈ J.ker) (v : List Bool) (hv : 1 ≤ v.count true) : word F E v x = 0 := by
    induction v with
    | nil => simp at hv
    | cons b v ih =>
      cases b
      · change F (word F E v x) = 0
        rw [ih (by simpa using hv),map_zero]
      · change E (word F E v x) = 0
        apply source_difference_zero I s source diag
        apply LinearMap.mem_ker.mpr
        rw [intertwines, LinearMap.mem_ker.mp hx, map_zero]
  apply LinearMap.ext
  intro x
  exact word_mem_then_zero F E x J.ker k 1 (enters x) kills w hw

/-- Strictness is impossible when the leading support consists of a source
singleton and a complementary component with regular binary zero and ternary one. -/
theorem no_strict_of_regular_source_component (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) (s o : Fin 4) (source : SourceSingleton I s)
    (hclass : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (hb : (localDigit I o .d1).det ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  apply strict_dim4_infinite_bitDegree I hw h00 hs
  refine ⟨5,bitDegree_of_leading_word_zero I 5 ?_⟩
  exact leading_word_zero_of_source_component I s o source hclass
    (sourceSingleton_binary_eq I s source h00 hw hs) 4 (local_regular_word_zero I hw h00 o hf hb)

/-- Any strict candidate with a source singleton and a three-state
complementary component has singular ternary one on that component. -/
theorem strict_source_component_middle_singular (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hclass : ∀ i, InClass I o i ↔ i ≠ s) :
    (localDigit I o .d1).det = 0 := by
  by_cases hz : leading I .f s s = 0
  · have hf := source_local_f_det_ne_zero_of_zero I s o source hclass h00 hw hs hz
    by_contra hb
    exact no_strict_of_regular_source_component I hw h00 s o source hclass hf hb r hs
  · have hp : 0 < leading I .f s s := lt_of_le_of_ne (I.nonneg .f s.castSucc s.castSucc) (Ne.symm hz)
    exact source_local_middle_det_zero_of_pos I s o source hclass h00 hw hs hp

/-- The padded middle digit of that component has rank exactly three. -/
theorem strict_source_component_middle_rank_three (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hclass : ∀ i, InClass I o i ↔ i ≠ s) :
    (localDigit I o .d1).rank = 3 :=
  rank_three_of_singular (strict_source_component_middle_singular I hw h00 hs s o source hclass)
    ((strict_rank_ge_three I hw h00 hs (s := .d1) trivial).trans
      (rank_localBlock I o _ (leading_supported I (a := .d1) trivial)))

/-- A singular digit on a three-state component of a strict candidate has rank two. -/
theorem strict_singular_three_state_rank_two (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (hclass : ∀ i, InClass I o i ↔ i ≠ s)
    (a : Sym) (ha : IsDigit a) (singular : (localDigit I o a).det = 0) :
    ((leading I a).submatrix s.succAbove s.succAbove).rank = 2 := by
  let M := (leading I a).submatrix s.succAbove s.succAbove
  have rank3 := rank_three_of_singular singular
    ((strict_rank_ge_three I hw h00 hs ha).trans (rank_localBlock I o _ (leading_supported I ha)))
  have rankBound := local_rank_le_minor_add_one I s o hclass a
  rw [rank3] at rankBound
  change 3 ≤ M.rank + 1 at rankBound
  have minorSingular : M.det = 0 := (local_det_minor I s o hclass a).symm.trans singular
  obtain ⟨v,hv,hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr minorSingular
  have kernel_ne : M.mulVecLin.ker ≠ ⊥ := by
    intro he
    have hmem : v ∈ M.mulVecLin.ker := hzero
    rw [he] at hmem
    exact hv ((Submodule.mem_bot ℝ).mp hmem)
  have kernel_dim := Submodule.one_le_finrank_iff.mpr kernel_ne
  have dim := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + Module.finrank ℝ M.mulVecLin.ker = Module.finrank ℝ (Fin 3 → ℝ) at dim
  rw [Module.finrank_fin_fun] at dim
  change M.rank = 2
  omega

/-- The actual three-state complementary middle digit has rank exactly two. -/
theorem strict_source_component_middle_rank_two (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hclass : ∀ i, InClass I o i ↔ i ≠ s) :
    ((leading I .d1).submatrix s.succAbove s.succAbove).rank = 2 :=
  strict_singular_three_state_rank_two I hw h00 hs s o hclass .d1 trivial
    (strict_source_component_middle_singular I hw h00 hs s o source hclass)

end
end LogicUnity.Lanes.AstraC4
