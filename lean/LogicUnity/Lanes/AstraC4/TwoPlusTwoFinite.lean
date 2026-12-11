import LogicUnity.Lanes.AstraC4.TwoPlusTwoComponents
import LogicUnity.Lanes.AstraC4.SingularBinaryPlane
import LogicUnity.Lanes.AstraC4.TwoStateSingularClassification
import LogicUnity.Lanes.AstraC4.SourcePaddedBitCertificate
import LogicUnity.Lanes.AstraC4.SourceBinaryPaddedBitCertificate
import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedBitCertificate
import LogicUnity.Lanes.AstraC4.SinkPaddedBitCertificate
import LogicUnity.Lanes.AstraC4.SinkLeftBinaryBitCertificate

/-! A finite component leaves only one side to pad in a `2+2` leading support. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

/-- Nonpersistence of a padded two-state block gives vanishing on its actual
minor after two differences, even with binary-zero factors interleaved. -/
theorem two_state_minor_word_zero_of_nonpersistent (I : MatrixInterp 4)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (w : List Bool) (hw : 2 ≤ w.count true) :
    word (componentMinor I e .f).mulVecLin
      ((componentMinor I e .t).mulVecLin - (componentMinor I e .f).mulVecLin) w = 0 := by
  classical
  push Not at finite
  obtain ⟨k, finite⟩ := finite
  let F := (componentMinor I e .f).mulVecLin
  let E := (componentMinor I e .t).mulVecLin - F
  have van (u : List Bool) (hu : k ≤ u.count true) (x : Fin 2 → ℝ) : word F E u x = 0 := by
    have project := componentProject_word I o e hc u (componentInclude e x)
    rw [componentProject_include, difference_word_apply, finite u hu, Matrix.zero_mulVec,
      map_zero] at project
    exact project.symm
  apply LinearMap.ext
  intro x
  have hbot : wordSpace F E x (max 2 k) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    simpa using van u ((le_max_right 2 k).trans hu) x
  have dim : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  have stable := stable_from_dimension F E x (max 2 k - 2)
  rw [dim, Nat.add_sub_of_le (le_max_left 2 k)] at stable
  rw [stable] at hbot
  simpa using hbot (word_mem F E x 2 w hw)

/-- If a two-state component is persistent, either every ternary digit can
pad the difference word, or one of the binary digits can do so. -/
theorem strict_persistent_two_state_trit_or_binary_pad (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :
    let D := fun a => (componentMinor I e a).mulVecLin
    let E := D .t - D .f
    (∀ c : Fin 3, Commute (D .f) (D (tritSym c)) ∧ TwoSidedPad E (D (tritSym c))) ∨
      ∃ b : Bool, Commute (D .f) (D (if b then .t else .f)) ∧ TwoSidedPad E (D (if b then .t else .f)) := by
  let D := fun a => (componentMinor I e a).mulVecLin
  let E := D .t - D .f
  change (∀ c : Fin 3, Commute (D .f) (D (tritSym c)) ∧ TwoSidedPad E (D (tritSym c))) ∨
    ∃ b : Bool, Commute (D .f) (D (if b then .t else .f)) ∧ TwoSidedPad E (D (if b then .t else .f))
  by_cases reg : (localDigit I o .f).det ≠ 0 ∧ (localDigit I o .t).det ≠ 0
  · left
    intro c
    obtain ⟨comm, right, left⟩ :=
      persistent_two_state_ternary_annihilation I hw h00 hs o e hc reg.1 reg.2 persistent c
    exact ⟨comm, right, left⟩
  have middle := strict_persistent_twoState_middle_singular I hw h00 hs o e hc persistent
  have sing : (localDigit I o .f).det = 0 ∨ (localDigit I o .t).det = 0 := by
    by_cases hf : (localDigit I o .f).det = 0
    · exact Or.inl hf
    · right
      by_contra ht
      exact reg ⟨hf, ht⟩
  obtain ⟨ft, fb, padB, padA, padC, padF, padT⟩ :=
    twoState_singular_binary_padding I hw h00 hs o e hc middle sing
  by_cases hf : (localDigit I o .f).det = 0
  · by_cases ht : (localDigit I o .t).det = 0
    · left
      have rel := componentMinor_linearRadix I o e hc hw
      intro c
      fin_cases c
      · exact ⟨rel.f0, padA hf⟩
      · exact ⟨fb, padB⟩
      · have pad := padC ht
        refine ⟨?_, pad⟩
        change D .f * D .d2 = D .d2 * D .f
        have eqF : D .f = D .t - E := by dsimp [E]; abel
        rw [eqF, sub_mul, mul_sub, pad.1, pad.2, sub_zero, sub_zero]
        exact rel.t2
    · right
      exact ⟨false, Commute.refl _, padF ht⟩
  · right
    exact ⟨true, ft, padT hf⟩

private theorem two_plus_two_right_pad (I : MatrixInterp 4)
    (source sink : Fin 2 ↪ Fin 4) (order : TwoComponentOrder I source sink)
    (a : Sym) (ha : IsDigit a)
    (localPad : let D := fun d => (componentMinor I source d).mulVecLin
      Commute (D .f) (D a) ∧ (D .t - D .f) * D a = 0)
    (finite : let D := fun d => (componentMinor I sink d).mulVecLin
      ∀ w : List Bool, 2 ≤ w.count true → word (D .f) (D .t - D .f) w = 0)
    (x : V4) (w : List Bool) (hwc : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I a).mulVecLin x) = 0 :=
  two_component_word_zero_between_optional_digits I source sink order none (some a) trivial ha 1 2
    (fun v u hu => word_right_pad_zero _ _ _ localPad.1 localPad.2 u hu v)
    (fun v u hu => LinearMap.congr_fun (finite u hu) v) x w hwc

private theorem two_plus_two_left_pad (I : MatrixInterp 4)
    (source sink : Fin 2 ↪ Fin 4) (order : TwoComponentOrder I source sink)
    (a : Sym) (ha : IsDigit a)
    (finite : let D := fun d => (componentMinor I source d).mulVecLin
      ∀ w : List Bool, 2 ≤ w.count true → word (D .f) (D .t - D .f) w = 0)
    (localPad : let D := fun d => (componentMinor I sink d).mulVecLin
      Commute (D .f) (D a) ∧ D a * (D .t - D .f) = 0)
    (x : V4) (w : List Bool) (hwc : 3 ≤ w.count true) :
    (leading I a).mulVecLin
      (word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w x) = 0 :=
  two_component_word_zero_between_optional_digits I source sink order (some a) none ha trivial 2 1
    (fun v u hu => LinearMap.congr_fun (finite u hu) v)
    (fun v u hu => word_left_pad_zero _ _ _ localPad.1 localPad.2 u hu v) x w hwc

/-- A persistent source with a finite sink is excluded by one right pad. -/
theorem no_strict_of_two_plus_two_persistent_source_finite_sink (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (source sink : Fin 2 ↪ Fin 4) (order : TwoComponentOrder I source sink) (os ot : Fin 4)
    (hcs : ∀ i, InClass I os i ↔ i ∈ Set.range source)
    (hct : ∀ i, InClass I ot i ↔ i ∈ Set.range sink)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I os .f) (localDigit I os .t - localDigit I os .f) w ≠ 0)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I ot .f) (localDigit I ot .t - localDigit I ot .f) w ≠ 0)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have localZero := two_state_minor_word_zero_of_nonpersistent I ot sink hct finite
  have pad := strict_persistent_two_state_trit_or_binary_pad I hw h00 hs os source hcs persistent
  rcases pad with trits | ⟨b, comm, zero⟩
  · have model := pad_bit_model_of_single_trit I 5 2 (fun c x w hwc =>
      two_plus_two_right_pad I source sink order _ (by fin_cases c <;> trivial)
        ⟨(trits c).1, (trits c).2.1⟩ localZero x w (by omega))
    exact no_strict_of_source_padded_bit_model I hw h00 model r hs
  · have model := pad_bit_model_of_fixed_binary_digit I b 6 2 (fun x w hwc =>
      two_plus_two_right_pad I source sink order _ (by cases b <;> trivial) ⟨comm, zero.1⟩
        localZero x w (by omega))
    cases b
    · exact no_strict_of_source_binary_padded_bit_model I hw h00 model r hs
    · exact no_strict_of_source_binary_one_padded_bit_model I hw h00 model r hs

/-- A finite source with a persistent sink is excluded by one left pad. -/
theorem no_strict_of_two_plus_two_finite_source_persistent_sink (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (source sink : Fin 2 ↪ Fin 4) (order : TwoComponentOrder I source sink) (os ot : Fin 4)
    (hcs : ∀ i, InClass I os i ↔ i ∈ Set.range source)
    (hct : ∀ i, InClass I ot i ↔ i ∈ Set.range sink)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I os .f) (localDigit I os .t - localDigit I os .f) w ≠ 0))
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I ot .f) (localDigit I ot .t - localDigit I ot .f) w ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have localZero := two_state_minor_word_zero_of_nonpersistent I os source hcs finite
  have pad := strict_persistent_two_state_trit_or_binary_pad I hw h00 hs ot sink hct persistent
  rcases pad with trits | ⟨b, comm, zero⟩
  · have model := sink_pad_model_of_trit_word_zero I 5 2 (fun c x w hwc =>
      two_plus_two_left_pad I source sink order _ (by fin_cases c <;> trivial) localZero
        ⟨(trits c).1, (trits c).2.2⟩ x w (by omega))
    exact no_strict_of_sink_padded_bit_model I hw h00 model r hs
  · have model := sink_pad_model_of_left_context I 6 0 2 (fun _ => binWord [b]) (by
      intro c hc x w hwc
      have padded := two_plus_two_left_pad I source sink order _ (by cases b <;> trivial) localZero
        ⟨comm, zero.2⟩ x w (by omega)
      cases b <;> simpa [binWord, AstraC3.linearWord, leading, MatrixInterp.eval] using padded)
    cases b
    · exact no_strict_of_sink_left_binary_zero_bit_model I hw h00 model r hs
    · exact no_strict_of_sink_left_binary_one_bit_model I hw h00 model r hs

/-- Finite difference bounds on both components give an unpadded ambient bound. -/
theorem no_strict_of_two_plus_two_finite_components (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (source sink : Fin 2 ↪ Fin 4) (order : TwoComponentOrder I source sink) (os ot : Fin 4)
    (hcs : ∀ i, InClass I os i ↔ i ∈ Set.range source)
    (hct : ∀ i, InClass I ot i ↔ i ∈ Set.range sink)
    (fs : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I os .f) (localDigit I os .t - localDigit I os .f) w ≠ 0))
    (ft : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I ot .f) (localDigit I ot .t - localDigit I ot .f) w ≠ 0)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  apply strict_dim4_infinite_bitDegree I hw h00 hs
  refine ⟨4, bitDegree_of_leading_word_zero I 4 (fun w hwc => ?_)⟩
  apply LinearMap.ext
  intro x
  exact two_component_word_zero_between_optional_digits I source sink order none none trivial trivial 2 2
    (fun y u hu => LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I os source hcs fs u hu) y)
    (fun y u hu => LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I ot sink hct ft u hu) y) x w hwc

/-- Both components in a strict `2+2` candidate must have persistent differences. -/
theorem strict_two_plus_two_components_persistent (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (source sink : Fin 2 ↪ Fin 4) (order : TwoComponentOrder I source sink) (os ot : Fin 4)
    (hcs : ∀ i, InClass I os i ↔ i ∈ Set.range source)
    (hct : ∀ i, InClass I ot i ↔ i ∈ Set.range sink) :
    (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I os .f) (localDigit I os .t - localDigit I os .f) w ≠ 0) ∧
    (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I ot .f) (localDigit I ot .t - localDigit I ot .f) w ≠ 0) := by
  by_cases ps : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
    bitTerm (localDigit I os .f) (localDigit I os .t - localDigit I os .f) w ≠ 0 <;>
  by_cases pt : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
    bitTerm (localDigit I ot .f) (localDigit I ot .t - localDigit I ot .f) w ≠ 0
  · exact ⟨ps, pt⟩
  · exact (no_strict_of_two_plus_two_persistent_source_finite_sink I hw h00 source sink order
      os ot hcs hct ps pt r hs).elim
  · exact (no_strict_of_two_plus_two_finite_source_persistent_sink I hw h00 source sink order
      os ot hcs hct ps pt r hs).elim
  · exact (no_strict_of_two_plus_two_finite_components I hw h00 source sink order
      os ot hcs hct ps pt r hs).elim

end
end LogicUnity.Lanes.AstraC4
