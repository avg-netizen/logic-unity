import LogicUnity.Lanes.AstraC4.ComponentRestriction
import LogicUnity.Lanes.AstraC4.TwoStateComponentRank
import LogicUnity.Lanes.AstraC4.SplitTernaryPlane
import LogicUnity.Lanes.AstraC4.PersistentLocalDifference

/-! The surviving binary difference on a regular-binary two-state component. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module DifferenceSpace

noncomputable section

/-- If ternary one is regular, the two binary digits are singular together. -/
theorem binary_singular_iff_of_regular_middle {F T A B C : Block}
    (rel : RadixRelations F T A B C) (hb : B.det ≠ 0) : F.det = 0 ↔ T.det = 0 := by
  constructor
  · intro hf
    have h := congrArg Matrix.det rel.t1
    rw [Matrix.det_mul, Matrix.det_mul, hf, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hb
  · intro ht
    have h := congrArg Matrix.det rel.f1
    rw [Matrix.det_mul, Matrix.det_mul, ht, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hb

/-- A strict candidate has a persistent component whose middle digit is
singular or whose two binary digits are both singular. -/
theorem strict_dim4_persistent_component_rank_dichotomy (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) :
    ∃ o : Fin 4, ((localDigit I o .d1).det = 0 ∨
      ((localDigit I o .f).det = 0 ∧ (localDigit I o .t).det = 0)) ∧
      ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
        bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0 := by
  obtain ⟨o, singular, persistent⟩ := strict_dim4_persistent_singular_component I hw h00 hs
  refine ⟨o,?_,persistent⟩
  by_cases hb : (localDigit I o .d1).det = 0
  · exact Or.inl hb
  · have hf := singular.resolve_right hb
    exact Or.inr ⟨hf,(binary_singular_iff_of_regular_middle (local_relations I hw o) hb).mp hf⟩

/-- On an actual two-state component with regular binary digits and persistent
binary words, the three ternary digits coincide. Their image and kernel give
two complementary lines. The binary digits agree on the image, and differ on
the kernel. -/
theorem persistent_two_state_component_structure (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :
    let D := componentMinor I e
    let A := (D .d0).mulVecLin
    finrank ℝ A.range = 1 ∧ finrank ℝ A.ker = 1 ∧ IsCompl A.range A.ker ∧
      D .d1 = D .d0 ∧ D .d2 = D .d0 ∧
      (∀ x ∈ A.range, D .t *ᵥ x = D .f *ᵥ x) ∧ (∃ x ∈ A.ker, D .t *ᵥ x ≠ D .f *ᵥ x) ∧
      ((D .t).mulVecLin - (D .f).mulVecLin).range = A.ker := by
  let D := componentMinor I e
  let G := fun a => (D a).mulVecLin
  have rl := componentMinor_linearRadix I o e hc hw
  have bf : Function.Bijective (G .f) := twoState_minor_bijective_of_regular I o e hc .f hf
  have bt : Function.Bijective (G .t) := twoState_minor_bijective_of_regular I o e hc .t ht
  have sing : (localDigit I o .d1).det = 0 := by
    by_contra hb
    obtain ⟨w,hcount,hn⟩ := persistent 4
    apply hn
    apply Matrix.mulVec_injective
    funext v
    rw [← difference_word_apply,local_regular_word_zero I hw h00 o hf hb w hcount]
    simp
  have hB : finrank ℝ (G .d1).range = 1 :=
    twoState_strict_singular_minor_rank_one I o e hc hw h00 hs (a := .d1) trivial sing
  have hA : finrank ℝ (G .d0).range = 1 := by
    rw [← (rl.common_image bf bt).1]
    exact hB
  have dim : finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  have onMinor : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧ word (G .f) (G .t-G .f) w ≠ 0 := by
    by_contra! hfinit
    obtain ⟨k,hk⟩ := hfinit
    obtain ⟨w,hcount,hn⟩ := persistent (max k 1)
    exact hn (local_bitTerm_zero_of_componentMinor I o e hc (max k 1) (le_max_right _ _)
      (fun v hv => hk v ((le_max_left _ _).trans hv)) w hcount)
  obtain ⟨hl,_,_,_,_,_,_,_,_⟩ := rank_one_ternary_plane_geometry dim rl bf bt hA
  obtain ⟨compl,agree,ba,ca,differ,hDiff⟩ := persistent_rank_one_ternary_plane dim rl bf bt hA onMinor
  have transfer {a b : Sym} (equality : G a = G b) : D a = D b :=
    Matrix.mulVec_injective (funext fun x => LinearMap.congr_fun equality x)
  exact ⟨hA,hl,compl,transfer ba,transfer ca,agree,differ,hDiff⟩

end
end LogicUnity.Lanes.AstraC4
