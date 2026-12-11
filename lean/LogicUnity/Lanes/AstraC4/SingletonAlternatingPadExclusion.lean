import LogicUnity.Lanes.AstraC4.SingletonAlternatingPadRRCertificate
import LogicUnity.Lanes.AstraC4.SingletonAlternatingPadRFCertificate
import LogicUnity.Lanes.AstraC4.SingletonAlternatingPadRTCertificate
import LogicUnity.Lanes.AstraC4.SingletonAlternatingPadFRCertificate
import LogicUnity.Lanes.AstraC4.SingletonAlternatingPadFFCertificate
import LogicUnity.Lanes.AstraC4.SingletonAlternatingPadFTCertificate
import LogicUnity.Lanes.AstraC4.SingletonAlternatingPadTRCertificate
import LogicUnity.Lanes.AstraC4.SingletonAlternatingPadTFCertificate
import LogicUnity.Lanes.AstraC4.SingletonAlternatingPadTTPrebucketedCertificate
import LogicUnity.Lanes.AstraC4.SingletonPadProfile

/-! Complete exclusion of the ordered alternating NPNP singleton layout.
All right-pad affine offsets are kept in every certificate. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

theorem no_strict_of_ordered_npnp_singletons (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (low : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (high : leading I .t (e 2) (e 2)=leading I .f (e 2) (e 2))
    (one : leading I .t (e 1) (e 1)≠leading I .f (e 1) (e 1))
    (three : leading I .t (e 3) (e 3)≠leading I .f (e 3) (e 3)) :
    ∀ r, ¬I.StrictlyOrients r := by
  obtain ⟨a,za⟩ := PadZeroProfile.of_unequal I e ht hw 1 one
  obtain ⟨b,zb⟩ := PadZeroProfile.of_unequal I e ht hw 3 three
  have M := singleton_alternating_pad_model I e ht low high a b za zb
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

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_ordered_npnp_singletons
