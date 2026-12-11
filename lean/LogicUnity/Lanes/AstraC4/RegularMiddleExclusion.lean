import LogicUnity.Lanes.AstraC4.RegularMiddleModel
import LogicUnity.Lanes.AstraC4.RegularMiddleCertificate

/-! The regular-binary middle two-state residual is excluded by a
balanced literal rewrite certificate across all three middle trits. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

theorem no_strict_of_regular_middle_pair (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  exact no_strict_of_regular_middle_model I hw h00
    (strict_regular_middle_shared_model I hw h00 hs first last middle order o hc hf ht hFirst hLast persistent 3 2) r hs

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_regular_middle_pair
