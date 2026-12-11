import LogicUnity.Lanes.AstraC4.TwoPlusTwoExclusion
import LogicUnity.Lanes.AstraC4.ThreeComponentCore

/-! Products on three actual leading blocks, numbered in matrix application order. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

private theorem three_components_right_pad_bound (I : MatrixInterp 4)
    (first : Fin 2 ↪ Fin 4) (middle last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (a : Sym) (ha : IsDigit a)
    (hMiddle : leading I .t (middle 0) (middle 0) = leading I .f (middle 0) (middle 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (comm : Commute (componentMinor I first .f).mulVecLin (componentMinor I first a).mulVecLin)
    (pad : TwoSidedPad ((componentMinor I first .t).mulVecLin - (componentMinor I first .f).mulVecLin)
      (componentMinor I first a).mulVecLin)
    (x : V4) (w : List Bool) (count : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I a).mulVecLin x) = 0 := by
  have z := three_component_padded_word_zero I first middle last order [] [some ⟨a, ha⟩] 1 1 1
    (fun v u hu => by
      simpa only [threeBlockAction, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, Option.elim_some] using word_right_pad_zero _ _ _ comm.eq pad.1 u hu v)
    (matching_singleton_word_zero I middle hMiddle)
    (fun v u hu => by
      simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply] using
        matching_singleton_word_zero I last hLast v u hu)
    x w count
  simpa only [threeBlockAction, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Module.End.one_apply, mul_one, Option.elim_some] using z

/-- A persistent pair at the first block reached by matrix application,
followed by two matching singletons, cannot support a strict rule. -/
private theorem no_strict_of_rightmost_persistent_pair_matching_singletons (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first : Fin 2 ↪ Fin 4) (middle last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range first)
    (hMiddle : leading I .t (middle 0) (middle 0) = leading I .f (middle 0) (middle 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have bound (a : Sym) (ha : IsDigit a)
      (comm : Commute (componentMinor I first .f).mulVecLin (componentMinor I first a).mulVecLin)
      (pad : TwoSidedPad ((componentMinor I first .t).mulVecLin - (componentMinor I first .f).mulVecLin)
        (componentMinor I first a).mulVecLin) :=
    three_components_right_pad_bound I first middle last order a ha hMiddle hLast comm pad
  rcases strict_persistent_two_state_trit_or_binary_pad I hw h00 hs o first hc persistent with trits | binary
  · exact no_strict_of_source_padded_bit_model I hw h00
      (pad_bit_model_of_single_trit I 5 2 (fun c => bound _ (by fin_cases c <;> trivial) (trits c).1 (trits c).2)) r hs
  · obtain ⟨b, comm, pad⟩ := binary
    cases b
    · exact no_strict_of_source_binary_padded_bit_model I hw h00
        (pad_bit_model_of_fixed_binary_zero I 6 2 (bound .f trivial comm pad)) r hs
    · exact no_strict_of_source_binary_one_padded_bit_model I hw h00
        (pad_bit_model_of_fixed_binary_digit I true 6 2 (bound .t trivial comm pad)) r hs

/-- The two-state block at the right of an ordered `2+1+1` support is
excluded when both singleton blocks have matching binary diagonals. -/
theorem no_strict_of_rightmost_pair_matching_singletons (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first : Fin 2 ↪ Fin 4) (middle last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range first)
    (hMiddle : leading I .t (middle 0) (middle 0) = leading I .f (middle 0) (middle 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  by_cases p : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0
  · exact no_strict_of_rightmost_persistent_pair_matching_singletons I hw h00 first middle last
      order o hc hMiddle hLast p r hs
  · apply strict_dim4_infinite_bitDegree I hw h00 hs
    refine ⟨4, bitDegree_of_leading_word_zero I 4 ?_⟩
    intro w count
    apply LinearMap.ext
    intro x
    have z := three_component_padded_word_zero I first middle last order [] [] 2 1 1
      (fun v u hu => by
        simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply,
          LinearMap.zero_apply] using
          LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I o first hc p u hu) v)
      (matching_singleton_word_zero I middle hMiddle)
      (fun v u hu => by
        simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply] using
          matching_singleton_word_zero I last hLast v u hu)
      x w count
    simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply,
      LinearMap.zero_apply] using z

/-- The two-state block at the left of an ordered `2+1+1` support is
excluded when both singleton blocks have matching binary diagonals. -/
theorem no_strict_of_leftmost_pair_matching_singletons (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first middle : Fin 1 ↪ Fin 4) (last : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range last)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hMiddle : leading I .t (middle 0) (middle 0) = leading I .f (middle 0) (middle 0)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have firstZero (v : Fin 1 → ℝ) (u : List Bool) (hu : 1 ≤ u.count true) :
      word (componentMinor I first .f).mulVecLin
        ((componentMinor I first .t).mulVecLin - (componentMinor I first .f).mulVecLin) u
          (threeBlockAction (fun a => (componentMinor I first a).mulVecLin) [] v) = 0 :=
    matching_singleton_word_zero I first hFirst _ u hu
  by_cases p : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0
  · have bound (a : Sym) (ha : IsDigit a)
        (comm : Commute (componentMinor I last .f).mulVecLin (componentMinor I last a).mulVecLin)
        (pad : TwoSidedPad ((componentMinor I last .t).mulVecLin - (componentMinor I last .f).mulVecLin)
          (componentMinor I last a).mulVecLin) (x : V4) (w : List Bool) (count : 2 < w.count true) :
        (leading I a).mulVecLin
          (word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w x) = 0 := by
      have z := three_component_padded_word_zero I first middle last order [some ⟨a, ha⟩] [] 1 1 1
        firstZero (matching_singleton_word_zero I middle hMiddle)
        (fun v u hu => by
          simpa only [threeBlockAction, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one, Option.elim_some] using word_left_pad_zero _ _ _ comm.eq pad.2 u hu v)
        x w count
      simpa only [threeBlockAction, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Module.End.one_apply, mul_one, Option.elim_some] using z
    rcases strict_persistent_two_state_trit_or_binary_pad I hw h00 hs o last hc p with trits | binary
    · exact no_strict_of_sink_padded_bit_model I hw h00
        (sink_pad_model_of_trit_word_zero I 5 2 (fun c => bound _ (by fin_cases c <;> trivial) (trits c).1 (trits c).2)) r hs
    · obtain ⟨b, comm, pad⟩ := binary
      have model := sink_pad_model_of_left_context I 6 0 2 (fun _ => binWord [b]) (by
        intro c _ x w count
        have z := bound _ (by cases b <;> trivial) comm pad x w count
        cases b <;> simpa [binWord, AstraC3.linearWord, leading, MatrixInterp.eval] using z)
      cases b
      · exact no_strict_of_sink_left_binary_zero_bit_model I hw h00 model r hs
      · exact no_strict_of_sink_left_binary_one_bit_model I hw h00 model r hs
  · apply strict_dim4_infinite_bitDegree I hw h00 hs
    refine ⟨4, bitDegree_of_leading_word_zero I 4 ?_⟩
    intro w count
    apply LinearMap.ext
    intro x
    have z := three_component_padded_word_zero I first middle last order [] [] 1 1 2
      firstZero (matching_singleton_word_zero I middle hMiddle)
      (fun v u hu => by
        simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply,
          LinearMap.zero_apply] using
          LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I o last hc p u hu) v)
      x w count
    simpa only [threeBlockAction, List.map_nil, List.prod_nil, Module.End.one_apply,
      LinearMap.zero_apply] using z

end
end LogicUnity.Lanes.AstraC4
