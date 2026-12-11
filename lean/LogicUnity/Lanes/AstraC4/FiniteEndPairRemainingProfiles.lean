import LogicUnity.Lanes.AstraC4.ActualPairPosition
import LogicUnity.Lanes.AstraC4.FiniteNPQRegularExclusion
import LogicUnity.Lanes.AstraC4.FiniteNPQFZeroExclusion
import LogicUnity.Lanes.AstraC4.FiniteQPNFZeroExclusion

/-! On an actual finite end pair, the f-zero middle profile is
excluded in both orders, and the regular middle is excluded in NPQ.
The remaining alternatives do not assume matching pair matrices or
regularity of the two binary matrix minors. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

inductive FiniteEndPairRemainingProfile (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4) : Prop
  | qpnRegular {mid last : Fin 1 ↪ Fin 4}
      (order : ThreeComponentOrder I pair mid last)
      (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
      (z : ∀ i, leading I (PadZeroProfile.regular.letter i) (mid 0) (mid 0)=0) :
      FiniteEndPairRemainingProfile I pair
  | qpnTZero {mid last : Fin 1 ↪ Fin 4}
      (order : ThreeComponentOrder I pair mid last)
      (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
      (z : ∀ i, leading I (PadZeroProfile.tZero.letter i) (mid 0) (mid 0)=0) :
      FiniteEndPairRemainingProfile I pair
  | npqTZero {first mid : Fin 1 ↪ Fin 4}
      (order : ThreeComponentOrder I first mid pair)
      (matching : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
      (z : ∀ i, leading I (PadZeroProfile.tZero.letter i) (mid 0) (mid 0)=0) :
      FiniteEndPairRemainingProfile I pair

theorem strict_finite_actual_end_pair_remaining_profiles (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0)) :
    FiniteEndPairRemainingProfile I pair := by
  rcases strict_actual_pair_end_patterns I hw h00 hs pair o hc outside with
    ⟨mid,last,⟨order⟩,unequal,matching,_,_⟩|⟨first,mid,⟨order⟩,matching,unequal,_,_⟩
  · obtain ⟨p,z⟩ := PadZeroProfile.of_unequal_middle I pair mid last order hw unequal
    cases p with
    | regular=>exact .qpnRegular order matching z
    | fZero=>exact (no_strict_of_finite_qpn_fZero I hw h00 pair mid last order o hc finite matching z r hs).elim
    | tZero=>exact .qpnTZero order matching z
  · obtain ⟨p,z⟩ := PadZeroProfile.of_unequal_middle I first mid pair order hw unequal
    cases p with
    | regular=>exact (no_strict_of_finite_npq_regular I hw h00 first mid pair order o hc finite matching z r hs).elim
    | fZero=>exact (no_strict_of_finite_npq_fZero I hw h00 first mid pair order o hc finite matching z r hs).elim
    | tZero=>exact .npqTZero order matching z

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.strict_finite_actual_end_pair_remaining_profiles
