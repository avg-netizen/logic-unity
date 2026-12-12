import LogicUnity.Lanes.AstraC4.FiniteEndPadPaletteModel
import LogicUnity.Lanes.AstraC4.FinitePairBinaryPaletteNPQR0PrebucketedCertificate

/-! Kernel replay rules out the actual finite NPQ regular profile. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

theorem no_strict_of_finite_npq_regular (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first mid pair) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0))
    (matching : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    (zp : ∀ i, leading I (PadZeroProfile.regular.letter i) (mid 0) (mid 0)=0) :
    ∀ r, ¬I.StrictlyOrients r := by
  exact no_strict_of_finite_pair_binary_palette_npq_r0_prebucketed_model I hw h00
    (npq_finite_palette_pad_model I 2 3 _ first mid pair order o hc finite matching
       (nonpersistent_binarySharedPalette_agrees I o pair 0 hc finite) _ zp)

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_finite_npq_regular
