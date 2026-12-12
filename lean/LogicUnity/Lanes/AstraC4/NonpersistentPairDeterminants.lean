import LogicUnity.Lanes.AstraC4.SingularPairEndPad

/-! A two-state strict candidate with exactly one singular binary
minor is necessarily persistent. This eliminates both one-singular
possibilities from the genuinely finite end-pair residual. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

private theorem local_digit_eq_of_minor_eq (I : MatrixInterp 4) (o : Fin 4) (e : Fin 2 ↪ Fin 4)
    (hc : ∀ i, InClass I o i ↔ i∈Set.range e)
    {a b : Sym} (eq : componentMinor I e a=componentMinor I e b) :
    localDigit I o a=localDigit I o b := by
  classical
  ext i j
  by_cases h : InClass I o i ∧ InClass I o j
  · obtain ⟨u,rfl⟩ := (hc i).mp h.1
    obtain ⟨v,rfl⟩ := (hc j).mp h.2
    have E := congrFun (congrFun eq u) v
    simpa only [localDigit,localBlock,if_pos h,componentMinor,Matrix.submatrix_apply] using E
  · simp only [localDigit,localBlock,if_neg h]

theorem persistent_of_exactly_one_singular_binary_minor (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (actual : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (sing : ((localDigit I o .f).det=0 ∧ (localDigit I o .t).det≠0) ∨
      ((localDigit I o .f).det≠0 ∧ (localDigit I o .t).det=0)) :
    ∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0 := by
  have hb : (localDigit I o .d1).det=0 := by
    have rel := local_relations I hw o
    rcases sing with ⟨hf,ht⟩|⟨hf,ht⟩
    · have D := congrArg Matrix.det rel.t1
      simp only [Matrix.det_mul,hf,mul_zero] at D
      exact (mul_eq_zero.mp D).resolve_left ht
    · have D := congrArg Matrix.det rel.f1
      simp only [Matrix.det_mul,ht,mul_zero] at D
      exact (mul_eq_zero.mp D).resolve_left hf
  have unequal : (componentMinor I pair .t).mulVecLin≠(componentMinor I pair .f).mulVecLin := by
    intro eq
    have E := Matrix.mulVec_injective (funext fun x=>LinearMap.congr_fun eq x)
    have G := congrArg Matrix.det (local_digit_eq_of_minor_eq I o pair actual E)
    rcases sing with ⟨hf,ht⟩|⟨hf,ht⟩
    · exact ht (G.trans hf)
    · exact hf (G.symm.trans ht)
  have one : (localDigit I o .f).det=0 ∨ (localDigit I o .t).det=0 :=
    sing.elim (fun a=>Or.inl a.1) (fun a=>Or.inr a.2)
  exact (twoState_singular_binary_persistent_iff I hw h00 hs o pair actual hb one).mpr unequal

theorem nonpersistent_pair_binary_difference_square_zero (I : MatrixInterp 4)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (actual : ∀ i, InClass I o i ↔ i∈Set.range e)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0)) :
    let D := (componentMinor I e .t).mulVecLin-(componentMinor I e .f).mulVecLin
    D*D=0 := by
  have H := two_state_minor_word_zero_of_nonpersistent I o e actual finite [true,true] (by decide)
  simpa only [DifferenceSpace.word_cons,DifferenceSpace.word_nil,if_true,mul_one] using H

theorem nonpersistent_pair_match_of_singular_middle_and_binary (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (actual : ∀ i, InClass I o i ↔ i∈Set.range e)
    (hb : (localDigit I o .d1).det=0)
    (sing : (localDigit I o .f).det=0 ∨ (localDigit I o .t).det=0)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0)) :
    (componentMinor I e .t).mulVecLin=(componentMinor I e .f).mulVecLin := by
  by_contra h
  exact finite ((twoState_singular_binary_persistent_iff I hw h00 hs o e actual hb sing).mpr h)

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.persistent_of_exactly_one_singular_binary_minor
#print axioms LogicUnity.Lanes.AstraC4.nonpersistent_pair_binary_difference_square_zero
#print axioms LogicUnity.Lanes.AstraC4.nonpersistent_pair_match_of_singular_middle_and_binary
