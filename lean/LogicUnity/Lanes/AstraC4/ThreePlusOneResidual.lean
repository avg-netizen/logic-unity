import LogicUnity.Lanes.AstraC4.SourceBinaryExclusion
import LogicUnity.Lanes.AstraC4.SinkBinaryExclusion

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

end LogicUnity.Lanes.AstraC4
