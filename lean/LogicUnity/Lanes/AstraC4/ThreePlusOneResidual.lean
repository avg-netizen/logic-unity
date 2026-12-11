import LogicUnity.Lanes.AstraC4.SourceBinaryExclusion
import LogicUnity.Lanes.AstraC4.SinkBinaryExclusion
import LogicUnity.Lanes.AstraC4.SinkSingleSingularExclusion
import LogicUnity.Lanes.AstraC4.SinkBothSingular
import LogicUnity.Lanes.AstraC4.ExactLeadingExclusion

/-! The remaining real dimension-four interpretations with a three-state support component. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

/-- A strict candidate with a three-state component has a sink singleton
and at least one singular binary digit on the three-state component. -/
theorem strict_dim4_three_plus_one_residual (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ≠ s) :
    SinkSingleton I s ∧ ¬ SourceSingleton I s ∧
      ((localDigit I o .f).det = 0 ∨ (localDigit I o .t).det = 0) := by
  have notSource (source : SourceSingleton I s) : False :=
    no_strict_of_three_state_source_component I hw h00 s o source hc r hs
  have sink : SinkSingleton I s := by
    intro a ha j hj
    by_contra hjEntry
    apply notSource
    intro b hb i hi
    by_contra hiEntry
    have sToO := returns_trans I (leading_supported I ha s j hjEntry) ((hc j).mpr hj).1
    have oToS := returns_trans I ((hc i).mpr hi).2 (leading_supported I hb i s hiEntry)
    exact ((hc s).mp ⟨sToO, oToS⟩) rfl
  refine ⟨sink, notSource, ?_⟩
  by_cases hf : (localDigit I o .f).det = 0
  · exact Or.inl hf
  · apply Or.inr
    by_contra ht
    exact no_strict_of_sink_regular_binaries I hw h00 s o sink hc hf ht r hs

/-- A sink singleton with one three-state complementary component cannot
occur under strict orientation. -/
theorem no_strict_of_three_state_sink_component (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s) :
    ∀ r, ¬ I.StrictlyOrients r := by
  by_cases hf : (localDigit I o .f).det = 0
  · by_cases ht : (localDigit I o .t).det = 0
    · exact no_strict_of_sink_both_singular_binaries I hw h00 s o sink hc hf ht
    · exact no_strict_of_sink_singular_f_regular_t I hw h00 s o sink hc hf ht
  · by_cases ht : (localDigit I o .t).det = 0
    · exact no_strict_of_sink_regular_f_singular_t I hw h00 s o sink hc hf ht
    · exact no_strict_of_sink_regular_binaries I hw h00 s o sink hc hf ht

/-- A three-state leading support component excludes strict orientation
in any real dimension-four interpretation with the usual first entries. -/
theorem no_strict_of_three_plus_one (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ≠ s) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have sink := (strict_dim4_three_plus_one_residual I hw h00 hs s o hc).1
  exact no_strict_of_three_state_sink_component I hw h00 s o sink hc r hs

/-- The leading support component containing a given state. -/
noncomputable def leadingComponent (I : MatrixInterp 4) (o : Fin 4) : Finset (Fin 4) := by
  classical
  exact Finset.univ.filter (InClass I o)

/-- Strict real dimension-four candidates have only singleton and two-state
leading support components. -/
theorem strict_dim4_component_card_le_two (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) : (leadingComponent I o).card ≤ 2 := by
  classical
  have size := Finset.card_le_card (Finset.subset_univ (leadingComponent I o))
  have upper : (leadingComponent I o).card ≤ 4 := by simpa using size
  by_contra! large
  obtain three | four : (leadingComponent I o).card = 3 ∨ (leadingComponent I o).card = 4 := by omega
  · have outside : (Finset.univ \ leadingComponent I o).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp [three]
    obtain ⟨s, eq⟩ := Finset.card_eq_one.mp outside
    have hc (i : Fin 4) : InClass I o i ↔ i ≠ s := by
      have mem := congrArg (fun U : Finset (Fin 4) => i ∈ U) eq
      simpa [leadingComponent] using not_congr (iff_of_eq mem)
    exact no_strict_of_three_plus_one I hw h00 s o hc r hs
  · have all : leadingComponent I o = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [four])
    have hc (i : Fin 4) : InClass I o i := by
      have mem : i ∈ leadingComponent I o := all.symm ▸ Finset.mem_univ i
      simpa [leadingComponent] using mem
    exact strict_connected_leading_dim4_impossible I h00 hw
      (fun i j => returns_trans I (hc i).1 (hc j).2) r hs

end LogicUnity.Lanes.AstraC4
