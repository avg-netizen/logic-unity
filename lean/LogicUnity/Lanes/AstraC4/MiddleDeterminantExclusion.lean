import LogicUnity.Lanes.AstraC4.BothSingularComponent
import LogicUnity.Lanes.AstraC4.RegularMiddleExclusion
import LogicUnity.Lanes.AstraC4.SingularMiddlePads
import LogicUnity.Lanes.AstraC4.SingularMiddle01Certificate
import LogicUnity.Lanes.AstraC4.SingularMiddle12Certificate

/-! All determinant choices for a persistent middle pair with matching
singleton endpoints. The doubly singular alternative is structural;
the regular and the two single-singular alternatives use distinct
literal certificates on the original marked evaluator. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

theorem no_strict_of_persistent_matching_middle_pair (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  by_cases f : (localDigit I o .f).det = 0 <;> by_cases t : (localDigit I o .t).det = 0
  · exact no_persistent_twoState_both_binary_singular I hw h00 hs o middle hc f t persistent
  · exact no_strict_of_singular_middle_01_model I hw h00
      (singular_f_middle_zero_one_model I hw h00 hs first last middle order o hc f t
        hFirst hLast persistent 3 3) r hs
  · exact no_strict_of_singular_middle_12_model I hw h00
      (singular_t_middle_one_two_model I hw h00 hs first last middle order o hc f t
        hFirst hLast persistent 3 3) r hs
  · exact no_strict_of_regular_middle_pair I hw h00 first last middle order o hc f t
      hFirst hLast persistent r hs

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_persistent_matching_middle_pair
