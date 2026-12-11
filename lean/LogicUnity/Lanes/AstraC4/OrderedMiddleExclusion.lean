import LogicUnity.Lanes.AstraC4.PairFiltration
import LogicUnity.Lanes.AstraC4.MiddleDeterminantExclusion

/-! Unconditional exclusion for the middle-pair placement of an ordered
`1 + 2 + 1` support decomposition. The singleton matching and
two-state persistence assumptions are derived, not imposed. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

theorem no_strict_of_ordered_middle_pair (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  exact no_strict_of_persistent_matching_middle_pair I hw h00 first last middle order o hc
    (strict_middle_pair_first_matching I hw h00 hs first last middle order o hc)
    (strict_three_component_last_singleton_matching I hw h00 hs first middle last order)
    (strict_middle_pair_persistent I hw h00 hs first last middle order o hc) r hs

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_ordered_middle_pair
