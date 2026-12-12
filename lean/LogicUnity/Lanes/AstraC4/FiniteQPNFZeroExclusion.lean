import LogicUnity.Lanes.AstraC4.FiniteEndPadPaletteModel
import LogicUnity.Lanes.AstraC4.FinitePairBinaryPaletteQPNF0PrebucketedCertificate

/-! Kernel replay rules out the actual finite QPN end-pair profile,
not merely an abstract palette with an assumed balance. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

theorem no_strict_of_finite_qpn_fZero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I pair mid last) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0))
    (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (zp : ∀ i, leading I (PadZeroProfile.fZero.letter i) (mid 0) (mid 0)=0) :
    ∀ r, ¬I.StrictlyOrients r := by
  exact no_strict_of_finite_pair_binary_palette_qpn_f0_prebucketed_model I hw h00
    (qpn_finite_palette_pad_model I 2 3 _ pair mid last order o hc finite matching
       (nonpersistent_binarySharedPalette_agrees I o pair 0 hc finite) _ zp)

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_finite_qpn_fZero
