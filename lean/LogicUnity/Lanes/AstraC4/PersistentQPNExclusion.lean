import LogicUnity.Lanes.AstraC4.BothSingularComponent
import LogicUnity.Lanes.AstraC4.QPNAlternatingPad
import LogicUnity.Lanes.AstraC4.SingletonAlternatingPadExclusion

/-! The NPNP balance is exact for the interleaved layout of a persistent
two-state QPN component too, irrespective of the two pad profiles. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

theorem no_strict_of_qpn_persistent_pad_profiles (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I pair mid last)
    (matchLast : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (a b : PadZeroProfile)
    (za : ∀ i, leading I (a.letter i) (mid 0) (mid 0)=0)
    (zb : ∀ i, EndPairPad I pair (b.letter i)) :
    ∀ r, ¬I.StrictlyOrients r := by
  have M := qpn_persistent_interleaved_model I pair mid last order matchLast a b za zb
  cases a <;> cases b
  · exact no_strict_of_singleton_alternating_pad_rr_model I hw h00 M
  · exact no_strict_of_singleton_alternating_pad_rf_model I hw h00 M
  · exact no_strict_of_singleton_alternating_pad_rt_model I hw h00 M
  · exact no_strict_of_singleton_alternating_pad_fr_model I hw h00 M
  · exact no_strict_of_singleton_alternating_pad_ff_model I hw h00 M
  · exact no_strict_of_singleton_alternating_pad_ft_model I hw h00 M
  · exact no_strict_of_singleton_alternating_pad_tr_model I hw h00 M
  · exact no_strict_of_singleton_alternating_pad_tf_model I hw h00 M
  · exact no_strict_of_singleton_alternating_pad_tt_prebucketed_model I hw h00 M

theorem no_strict_of_persistent_qpn (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I pair mid last)
    (actual : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (matchLast : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (unequal : leading I .t (mid 0) (mid 0)≠leading I .f (mid 0) (mid 0))
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0) :
    ∀ r, ¬I.StrictlyOrients r := by
  intro r hs
  obtain ⟨a,za⟩ := PadZeroProfile.of_unequal_middle I pair mid last order hw unequal
  by_cases hf : (localDigit I o .f).det=0 <;>
    by_cases ht : (localDigit I o .t).det=0
  · exact no_persistent_twoState_both_binary_singular I hw h00 hs o pair actual hf ht persistent
  · exact no_strict_of_qpn_persistent_pad_profiles I hw h00 pair mid last order matchLast
      a .fZero za (persistent_f_singular_end_pair_pads I hw h00 hs o pair actual hf ht persistent) r hs
  · exact no_strict_of_qpn_persistent_pad_profiles I hw h00 pair mid last order matchLast
      a .tZero za (persistent_t_singular_end_pair_pads I hw h00 hs o pair actual hf ht persistent) r hs
  · exact no_strict_of_qpn_persistent_pad_profiles I hw h00 pair mid last order matchLast
      a .regular za (persistent_regular_end_pair_pads I hw h00 hs o pair actual hf ht persistent) r hs

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_persistent_qpn
