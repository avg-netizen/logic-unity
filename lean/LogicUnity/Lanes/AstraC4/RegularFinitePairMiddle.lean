import LogicUnity.Lanes.AstraC4.NonpersistentPairDeterminants
import LogicUnity.Lanes.AstraC4.NilpotentTernaryComponent

/-! On an actual regular-binary two-state component the incident
rank-one ternary line would isolate a coordinate. With a split
ternary line, nonpersistence forces the binaries to agree. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module DifferenceSpace

noncomputable section

theorem regular_two_state_ternary_line_is_split (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (o : Fin 4) (e : Fin 2 ↪ Fin 4)
    (hc : ∀ i, InClass I o i ↔ i∈Set.range e)
    (hf : (localDigit I o .f).det≠0) (ht : (localDigit I o .t).det≠0)
    (hr : finrank ℝ (componentMinor I e .d0).mulVecLin.range=1) :
    (componentMinor I e .d0).mulVecLin.ker≠(componentMinor I e .d0).mulVecLin.range := by
  intro incident
  let D := fun a => (componentMinor I e a).mulVecLin
  let A := D .d0
  have rel := componentMinor_linearRadix I o e hc hw
  have bf := twoState_minor_bijective_of_regular I o e hc .f hf
  have bt := twoState_minor_bijective_of_regular I o e hc .t ht
  have dim : finrank ℝ (Fin 2→ℝ)=2 := by simp
  obtain ⟨kerdim,kb,kc,fl,tl,_,_,_,_⟩ := rank_one_ternary_plane_geometry dim rel bf bt hr
  have nilA : IsNilpotent A := by
    refine ⟨2,LinearMap.ext fun x=>?_⟩
    change A (A x)=0
    exact LinearMap.mem_ker.mp (incident.symm ▸ LinearMap.mem_range_self A x)
  obtain ⟨j,hj⟩ := nonnegative_nilpotent_zero_column (componentMinor I e .d0)
    (fun i j=>I.nonneg .d0 (e i).castSucc (e j).castSucc) nilA
  let u : Fin 2→ℝ := Pi.single j 1
  have un : u≠0 := by intro z; have h := congrFun z j; simp [u] at h
  have eval (a : Sym) (i : Fin 2) : D a u i=componentMinor I e a i j := by
    change ((componentMinor I e a)*ᵥPi.single j 1) i=_
    simp
  have uk : u∈A.ker := by
    change A u=0
    funext i
    exact (eval .d0 i).trans (hj i)
  have line : Submodule.span ℝ {u}=A.ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (by simpa using uk)
    · rw [finrank_span_singleton un,kerdim]
  have inv (a : Sym) (ha : IsDigit a) : D a u∈A.ker := by
    cases a with
    | f=>exact fl ▸ Submodule.mem_map_of_mem uk
    | t=>exact tl ▸ Submodule.mem_map_of_mem uk
    | d0=>rw [LinearMap.mem_ker.mp uk]; exact A.ker.zero_mem
    | d1=>
      have hx : u∈(D .d1).ker := kb.symm ▸ uk
      rw [LinearMap.mem_ker.mp hx]
      exact A.ker.zero_mem
    | d2=>
      have hx : u∈(D .d2).ker := kc.symm ▸ uk
      rw [LinearMap.mem_ker.mp hx]
      exact A.ker.zero_mem
    | lmark | rmark=>exact ha.elim
  have hz (a : Sym) (ha : IsDigit a) (l : Fin 2) (hl : l≠j) :
      componentMinor I e a l j=0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line.symm ▸ inv a ha)
    rw [←eval,←hc]
    simp [u,Pi.single_eq_of_ne hl]
  obtain ⟨i,hi⟩ : ∃ i : Fin 2,i≠j := exists_ne j
  exact component_not_isolated_column I o e hc hi hz

theorem regular_nonpersistent_pair_matches_of_singular_middle (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range e)
    (hf : (localDigit I o .f).det≠0) (ht : (localDigit I o .t).det≠0)
    (hb : (localDigit I o .d1).det=0)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0)) :
    (componentMinor I e .t).mulVecLin=(componentMinor I e .f).mulVecLin := by
  let D := fun a => (componentMinor I e a).mulVecLin
  have rel := componentMinor_linearRadix I o e hc hw
  have bf := twoState_minor_bijective_of_regular I o e hc .f hf
  have bt := twoState_minor_bijective_of_regular I o e hc .t ht
  have dim : finrank ℝ (Fin 2→ℝ)=2 := by simp
  have hB : finrank ℝ (D .d1).range=1 :=
    twoState_strict_singular_minor_rank_one I o e hc hw h00 hs (a:=.d1) trivial hb
  have hA : finrank ℝ (D .d0).range=1 := by
    rw [←(rel.common_image bf bt).1]
    exact hB
  have split := regular_two_state_ternary_line_is_split I hw o e hc hf ht hA
  obtain ⟨comp,agree,_,_,_⟩ := split_rank_one_ternary_plane dim rel bf bt hA split
  have agreeKer (x : Fin 2→ℝ) (hx : x∈(D .d0).ker) : D .t x=D .f x := by
    by_contra neq
    have persist := (rank_one_plane_persistent_iff_kernel_disagreement dim rel bf bt hA).mpr ⟨x,hx,neq⟩
    obtain ⟨w,hc',h⟩ := persist 2
    exact h (two_state_minor_word_zero_of_nonpersistent I o e hc finite w hc')
  apply LinearMap.ext
  intro x
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (comp.sup_eq_top ▸ Submodule.mem_top :
    x ∈ (D .d0).range⊔(D .d0).ker)
  rw [map_add,map_add,agree u hu,agreeKer v hv]

theorem nonmatching_finite_actual_pair_middle_invertible (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range e)
    (neq : (componentMinor I e .t).mulVecLin≠(componentMinor I e .f).mulVecLin)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0)) :
    (localDigit I o .d1).det≠0 := by
  intro hb
  by_cases hf : (localDigit I o .f).det=0
  · exact neq (nonpersistent_pair_match_of_singular_middle_and_binary I hw h00 hs o e hc hb (.inl hf) finite)
  by_cases ht : (localDigit I o .t).det=0
  · exact neq (nonpersistent_pair_match_of_singular_middle_and_binary I hw h00 hs o e hc hb (.inr ht) finite)
  exact neq (regular_nonpersistent_pair_matches_of_singular_middle I hw h00 hs o e hc hf ht hb finite)

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.nonmatching_finite_actual_pair_middle_invertible
