import LogicUnity.Lanes.AstraC3.LocalBlocks
import LogicUnity.Lanes.AstraC4.FilteredDifferenceDegree
import LogicUnity.Lanes.AstraC4.MarkedDegreeFinite
import LogicUnity.Lanes.AstraC4.TernaryImage

/-! Coordinate restriction of the padded exact radix equations to an enumerated
support component. A word containing a binary difference vanishes on the padding. -/

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

variable (I : MatrixInterp 4) (o : Fin 4) {n : ℕ} (e : Fin n ↪ Fin 4)

/-- The actual principal digit on the selected coordinates. -/
def componentMinor (a : Sym) : Matrix (Fin n) (Fin n) ℝ := (leading I a).submatrix e e

/-- Coordinate projection to the enumerated component. -/
def componentProject : (Fin 4 → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj (e i)

/-- Inclusion by zero extension on coordinates outside the component. -/
def componentInclude : (Fin n → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := by
  classical exact LinearMap.pi fun i =>
    if h : i ∈ Set.range e then LinearMap.proj h.choose else 0

@[simp] theorem componentInclude_at (x : Fin n → ℝ) (i : Fin n) :
    componentInclude e x (e i) = x i := by
  classical
  simp [componentInclude]

@[simp] theorem componentInclude_out (x : Fin n → ℝ) {i : Fin 4} (hi : i ∉ Set.range e) :
    componentInclude e x i = 0 := by
  classical
  change ¬ ∃ j, e j = i at hi
  simp [componentInclude, hi]

@[simp] theorem componentProject_include (x : Fin n → ℝ) :
    componentProject e (componentInclude e x) = x := by
  funext i
  exact componentInclude_at e x i

variable (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
include hc

/-- On the component the padded digit is its ordinary principal minor. -/
theorem localDigit_at_component (a : Sym) (i j : Fin n) :
    localDigit I o a (e i) (e j) = componentMinor I e a i j := by
  classical
  simp [componentMinor, localDigit, localBlock, hc]

/-- Every padded digit fixes each coordinate outside the component. -/
theorem localDigit_outside (a : Sym) (x : Fin 4 → ℝ) {i : Fin 4} (hi : i ∉ Set.range e) :
    (localDigit I o a *ᵥ x) i = x i := by
  classical
  have row (j : Fin 4) : localDigit I o a i j = (1 : Block) i j := by
    simp [localDigit, localBlock, hc, hi]
  change ∑ j, localDigit I o a i j * x j = x i
  simp only [row]
  exact congrFun (Matrix.one_mulVec x) i

/-- Projection intertwines each padded digit with its actual principal minor. -/
theorem componentProject_digit (a : Sym) (x : Fin 4 → ℝ) :
    componentProject e (localDigit I o a *ᵥ x) =
      componentMinor I e a *ᵥ componentProject e x := by
  classical
  funext i
  change ∑ j, localDigit I o a (e i) j * x j = ∑ j, componentMinor I e a i j * x (e j)
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro j hj
    have hij : e i ≠ j := fun he => hj ⟨i, he⟩
    simp [localDigit, localBlock, hc, hj, Matrix.one_apply_ne hij]
  · intro j
    rw [localDigit_at_component I o e hc]

/-- Zero extension also intertwines each minor with the padded digit. -/
theorem componentInclude_digit (a : Sym) (x : Fin n → ℝ) :
    componentInclude e (componentMinor I e a *ᵥ x) =
      localDigit I o a *ᵥ componentInclude e x := by
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [componentInclude_at]
    have h := componentProject_digit I o e hc a (componentInclude e x)
    rw [componentProject_include] at h
    exact (congrFun h j).symm
  · rw [componentInclude_out e _ hi, localDigit_outside I o e hc _ _ hi,
      componentInclude_out e _ hi]

/-- The five actual component digits satisfy all six exact radix equations. -/
theorem componentMinor_linearRadix (hw : I.WeaklyOrients) :
    let D := fun a => (componentMinor I e a).mulVecLin
    LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2) := by
  let D := fun a => (componentMinor I e a).mulVecLin
  have transfer {a b c d : Sym}
      (h : localDigit I o a * localDigit I o b = localDigit I o c * localDigit I o d) :
      D a * D b = D c * D d := by
    apply LinearMap.ext
    intro x
    change componentMinor I e a *ᵥ (componentMinor I e b *ᵥ x) =
      componentMinor I e c *ᵥ (componentMinor I e d *ᵥ x)
    have hh := congrArg (fun (M : Block) => componentProject e (M *ᵥ componentInclude e x)) h
    simpa only [← Matrix.mulVec_mulVec, componentProject_digit I o e hc, componentProject_include]
      using hh
  have rel := local_relations I hw o
  exact ⟨transfer rel.f0, transfer rel.f1, transfer rel.f2,
    transfer rel.t0, transfer rel.t1, transfer rel.t2⟩

/-- The binary difference vanishes in every coordinate outside the component. -/
theorem local_difference_outside (x : Fin 4 → ℝ) {i : Fin 4} (hi : i ∉ Set.range e) :
    ((localDigit I o .t - localDigit I o .f) *ᵥ x) i = 0 := by
  rw [Matrix.sub_mulVec, Pi.sub_apply, localDigit_outside I o e hc _ _ hi,
    localDigit_outside I o e hc _ _ hi, sub_self]

/-- A word with a difference has zero output in each padding coordinate. -/
theorem local_difference_word_outside (w : List Bool) (hw : 1 ≤ w.count true)
    (x : Fin 4 → ℝ) {i : Fin 4} (hi : i ∉ Set.range e) :
    word (localDigit I o .f).mulVecLin
      (localDigit I o .t - localDigit I o .f).mulVecLin w x i = 0 := by
  induction w with
  | nil => simp at hw
  | cons b w ih =>
    cases b
    · change (localDigit I o .f *ᵥ _) i = 0
      rw [localDigit_outside I o e hc _ _ hi]
      exact ih (by simpa using hw)
    · exact local_difference_outside I o e hc _ hi

/-- Projection intertwines every binary word in the padded and actual digits. -/
theorem componentProject_word (w : List Bool) (x : Fin 4 → ℝ) :
    componentProject e (word (localDigit I o .f).mulVecLin
      (localDigit I o .t - localDigit I o .f).mulVecLin w x) =
    word (componentMinor I e .f).mulVecLin
      ((componentMinor I e .t).mulVecLin - (componentMinor I e .f).mulVecLin) w
      (componentProject e x) := by
  apply word_intertwines
  · exact componentProject_digit I o e hc .f
  · intro v
    change componentProject e ((localDigit I o .t - localDigit I o .f) *ᵥ v) = _
    rw [Matrix.sub_mulVec, map_sub, componentProject_digit I o e hc, componentProject_digit I o e hc]
    rfl

/-- A positive difference-count threshold for actual component words gives the
same threshold for the identity-padded matrix words. -/
theorem local_bitTerm_zero_of_componentMinor (k : ℕ) (hk : 1 ≤ k)
    (hminor : ∀ w : List Bool, k ≤ w.count true →
      word (componentMinor I e .f).mulVecLin
        ((componentMinor I e .t).mulVecLin - (componentMinor I e .f).mulVecLin) w = 0)
    (w : List Bool) (hw : k ≤ w.count true) :
    bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w = 0 := by
  apply Matrix.mulVec_injective
  funext x i
  rw [← difference_word_apply, Matrix.zero_mulVec, Pi.zero_apply]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    have h := componentProject_word I o e hc w x
    rw [hminor w hw] at h
    exact congrFun h j
  · exact local_difference_word_outside I o e hc w (hk.trans hw) x hi

/-- Persistent difference words for a padded block also persist on its minor. -/
theorem componentMinor_persistent_of_local
    (hp : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :
    ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      word (componentMinor I e .f).mulVecLin
        ((componentMinor I e .t).mulVecLin - (componentMinor I e .f).mulVecLin) w ≠ 0 := by
  intro k
  by_contra! all
  obtain ⟨w, hw, hnonzero⟩ := hp (max k 1)
  exact hnonzero (local_bitTerm_zero_of_componentMinor I o e hc (max k 1)
    (le_max_right _ _) (fun v hv => all v ((le_max_left _ _).trans hv)) w hw)

end
end LogicUnity.Lanes.AstraC4
