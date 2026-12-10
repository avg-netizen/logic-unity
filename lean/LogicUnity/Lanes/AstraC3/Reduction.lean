import LogicUnity.Lanes.AstraC3.BitDegree
import LogicUnity.TrackC.ProofsBitMoments4

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2
noncomputable section

theorem no_strict_of_regular (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) (hf : (leading I .f).det ≠ 0) (hb : (leading I .d1).det ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r :=
  Moments4.no_strict_of_bitDegree4 I hw h00 (regular_bit_degree I hw h00 hf hb)

/-- All binary and ternary determinant degeneracies compatible with strictness. -/
theorem strict_singular_families (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) :
    let δ := fun s => (leading I s).det
    (δ .f = 0 ∧ δ .t = 0) ∨
    (δ .f ≠ 0 ∧ δ .t = 0 ∧ δ .d1 = 0 ∧ δ .d2 = 0) ∨
    (δ .t ≠ 0 ∧ δ .f = 0 ∧ δ .d0 = 0 ∧ δ .d1 = 0) ∨
    (δ .f ≠ 0 ∧ δ .t ≠ 0 ∧ δ .d0 = 0 ∧ δ .d1 = 0 ∧ δ .d2 = 0) := by
  let δ := fun s => (leading I s).det
  obtain ⟨_,h1,h2,_,h4,_⟩ := radix_components I hw
  have e1 := congrArg Matrix.det h1
  have e2 := congrArg Matrix.det h2
  have e4 := congrArg Matrix.det h4
  simp only [Matrix.det_mul, component_det I (a:=.f) trivial, component_det I (a:=.t) trivial,
    component_det I (a:=.d0) trivial, component_det I (a:=.d1) trivial,
    component_det I (a:=.d2) trivial] at e1 e2 e4
  change δ .f * δ .d1 = δ .d0 * δ .t at e1
  change δ .f * δ .d2 = δ .d1 * δ .f at e2
  change δ .t * δ .d1 = δ .d2 * δ .f at e4
  by_cases f : δ .f = 0
  · by_cases t : δ .t = 0
    · exact Or.inl ⟨f,t⟩
    · rw [f,zero_mul] at e1
      rw [f,mul_zero] at e4
      exact Or.inr (Or.inr (Or.inl ⟨t,f,(mul_eq_zero.mp e1.symm).resolve_right t,
        (mul_eq_zero.mp e4).resolve_left t⟩))
  · have b : δ .d1 = 0 := by
      by_contra hn
      exact no_strict_of_regular I h00 hw f hn r hs
    rw [b,zero_mul] at e2
    have c := (mul_eq_zero.mp e2).resolve_left f
    by_cases t : δ .t = 0
    · exact Or.inr (Or.inl ⟨f,t,b,c⟩)
    · rw [b,mul_zero] at e1
      exact Or.inr (Or.inr (Or.inr ⟨f,t,(mul_eq_zero.mp e1.symm).resolve_right t,b,c⟩))

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.no_strict_of_regular
#print axioms LogicUnity.Lanes.AstraC3.strict_singular_families
