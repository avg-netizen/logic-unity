import LogicUnity.Lanes.AstraC4.TernaryInnerLine
import LogicUnity.Lanes.AstraC4.DifferenceSpace

/-! Binary difference words in the incident three-state ternary geometry. -/

namespace LogicUnity.Lanes.AstraC4

open Module DifferenceSpace

/-- For a rank-two ternary digit whose kernel lies in its image and whose
second image escapes its kernel, two binary differences annihilate every input. -/
theorem three_state_incident_two_differences_zero {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {F T A B C : Module.End ℝ V}
    (hV : finrank ℝ V = 3) (rel : LinearRadix F T A B C)
    (bf : Function.Bijective F) (bt : Function.Bijective T) (hA : finrank ℝ A.range = 2)
    (incident : A.ker ≤ A.range) (escapes : ¬ A.range.map A ≤ A.ker)
    (w : List Bool) (hw : 2 ≤ w.count true) : word F (T - F) w = 0 := by
  obtain ⟨enters, agrees⟩ := ternary_inner_binary_descent hV rel bf bt hA incident escapes
  obtain ⟨_, _, invariant, _⟩ := rel.common_image bf bt
  apply LinearMap.ext
  intro x
  have first : wordSpace F (T - F) x 1 ≤ A.range := by
    rw [wordSpace_succ]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, y, _, rfl⟩
    induction a with
    | zero => simpa using enters y
    | succ a ih =>
      simpa [pow_succ', Module.End.mul_apply] using invariant.le (Submodule.mem_map_of_mem ih)
  have second : wordSpace F (T - F) x 2 ≤ ⊥ := by
    rw [wordSpace_succ]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, y, hy, rfl⟩
    simp [LinearMap.sub_apply, agrees y (first hy)]
  exact second (word_mem F (T - F) x 2 w hw)

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.three_state_incident_two_differences_zero
