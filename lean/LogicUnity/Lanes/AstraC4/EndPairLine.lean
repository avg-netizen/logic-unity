import LogicUnity.Lanes.AstraC4.RadixLine
import LogicUnity.Lanes.AstraC4.ActualPairPosition
import LogicUnity.Lanes.AstraC4.RegularFinitePairMiddle
import LogicUnity.Lanes.AstraC4.QPNEnd

/-! Strict two-state components with singleton complement.
Combining the single-pad exclusion with the common line forces all
four binary entries to differ in the finite case. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module

theorem strict_actual_pair_nonmatching (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j) :
    (componentMinor I pair .t).mulVecLin ≠ (componentMinor I pair .f).mulVecLin := by
  intro eq
  rcases strict_actual_pair_end_patterns I hw h00 hs pair o hc outside with
    ⟨mid,last,⟨ord⟩,ne,_,_,_⟩|⟨first,mid,⟨ord⟩,_,ne,_,_⟩
  · exact no_strict_of_matching_qpn_middle_trit_zero I hw h00 pair mid last ord eq
      (three_component_middle_unequal_zero I hw pair mid last ord ne) r hs
  exact no_strict_of_matching_npq_middle_trit_zero I hw h00 first mid pair ord o hc eq
    (three_component_middle_unequal_zero I hw first mid pair ord ne) r hs

private theorem line_full_support (I : MatrixInterp 4) (o : Fin 4) (pair : Fin 2 ↪ Fin 4)
    (hc : ∀ i, InClass I o i ↔ i∈Set.range pair) (L : Submodule ℝ (Fin 2 → ℝ))
    (dim : finrank ℝ L = 1)
    (inv : ∀ a, IsDigit a → ∀ x ∈ L, (componentMinor I pair a).mulVecLin x ∈ L)
    (x : Fin 2 → ℝ) (hx : x ∈ L) (ne : x ≠ 0) (i : Fin 2) : x i ≠ 0 := by
  intro zero
  obtain ⟨j,nz⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact ne (funext h)
  have ij : i ≠ j := by rintro rfl; exact nz zero
  have span : Submodule.span ℝ {x} = L := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    rw [finrank_span_singleton ne,dim]
  have unique (l : Fin 2) (lj : l ≠ j) : l = i := by omega
  apply component_not_isolated_column I o pair hc ij
  intro a ha l lj
  rw [unique l lj]
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp (span.symm ▸ inv a ha x hx :
    (componentMinor I pair a).mulVecLin x ∈ Submodule.span ℝ {x})
  have row : (componentMinor I pair a *ᵥ x) i = 0 := by
    change (componentMinor I pair a).mulVecLin x i = 0
    rw [←eq,Pi.smul_apply,zero,smul_zero]
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single j] at row
  · exact (mul_eq_zero.mp row).resolve_right nz
  · intro k _ kj
    rw [unique k kj,zero,mul_zero]
  · simp

theorem strict_finite_actual_pair_entries (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)) :
    (localDigit I o .d1).det ≠ 0 ∧
    ∀ i j, componentMinor I pair .t i j ≠ componentMinor I pair .f i j := by
  have ne := strict_actual_pair_nonmatching I hw h00 hs o pair hc outside
  refine ⟨nonmatching_finite_actual_pair_middle_invertible I hw h00 hs o pair hc ne finite,?_⟩
  let D := (componentMinor I pair .t).mulVecLin - (componentMinor I pair .f).mulVecLin
  obtain ⟨line,dim,inv⟩ := finite_component_difference_line I hw o pair hc ne finite
  have full := line_full_support I o pair hc D.ker dim inv
  intro i j
  let v : Fin 2 → ℝ := Pi.single j 1
  have nz : D v ≠ 0 := by
    intro hz
    obtain ⟨k,kj⟩ : ∃ k : Fin 2, k ≠ j := exists_ne j
    have vn : v ≠ 0 := by intro h; have := congrFun h j; simp [v] at this
    exact full v (LinearMap.mem_ker.mpr hz) vn k (Pi.single_eq_of_ne kj _)
  have h := full (D v) (line ▸ LinearMap.mem_range_self D v) nz i
  change (componentMinor I pair .t *ᵥ v) i - (componentMinor I pair .f *ᵥ v) i ≠ 0 at h
  simpa [v,sub_eq_zero] using h

private theorem matching_mask (I : MatrixInterp 4) (e : Fin 1 ↪ Fin 4)
    (eq : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (w : List ThreeBlockFactor) (h : 1 ≤ w.countP Option.isNone) :
    ∀ v, threeBlockAction (fun a => (componentMinor I e a).mulVecLin) w v = 0 := by
  have same : componentMinor I e .t=componentMinor I e .f := by
    ext i j
    fin_cases i
    fin_cases j
    exact eq
  intro v
  induction w with
  | nil => simp at h
  | cons a w ih =>
    cases a with
    | none => simp [threeBlockAction,same]
    | some a =>
      rw [show some a :: w = [some a] ++ w from rfl,block_action_append,Module.End.mul_apply,
        ih (by simpa using h),map_zero]

/-- The split is fixed by the block order, independently of the masks.
Each side may contain arbitrary binary and ternary digits. -/
theorem strict_finite_actual_pair_mixed_cut (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)) :
    ∃ k : ℕ, (k=1 ∨ k=2) ∧ ∀ l r : List ThreeBlockFactor,
      k ≤ l.countP Option.isNone → 3-k ≤ r.countP Option.isNone →
      ∀ x, threeBlockAction (fun a => (leading I a).mulVecLin)
        (l ++ [some ⟨.d1,trivial⟩] ++ r) x = 0 := by
  have z {m n : ℕ} (first : Fin n ↪ Fin 4) (mid : Fin 1 ↪ Fin 4) (last : Fin m ↪ Fin 4)
      (ord : ThreeComponentOrder I first mid last)
      (ne : leading I .t (mid 0) (mid 0) ≠ leading I .f (mid 0) (mid 0)) :
      ∀ v, threeBlockAction (fun a => (componentMinor I mid a).mulVecLin)
        [some ⟨.d1,trivial⟩] v = 0 := by
    have M : componentMinor I mid .d1 = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      exact three_component_middle_unequal_zero I hw first mid last ord ne
    simp [threeBlockAction,M]
  rcases strict_actual_pair_end_patterns I hw h00 hs pair o hc outside with
    ⟨mid,last,⟨ord⟩,ne,eq,_,_⟩|⟨first,mid,⟨ord⟩,eq,ne,_,_⟩
  · exact ⟨1,Or.inl rfl,fun l r hl hr=>three_component_product_zero I pair mid last ord r _ l
      (finite_component_two_differences I hw o pair hc finite r hr)
      (z pair mid last ord ne) (matching_mask I last eq l hl)⟩
  exact ⟨2,Or.inr rfl,fun l r hl hr=>three_component_product_zero I first mid pair ord r _ l
    (matching_mask I first eq r hr) (z first mid pair ord ne)
    (finite_component_two_differences I hw o pair hc finite l hl)⟩

end LogicUnity.Lanes.AstraC4
