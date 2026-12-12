import LogicUnity.Lanes.AstraC4.QPNLine
import LogicUnity.Lanes.AstraC4.FinitePairFullPaletteQPNRXPrebucketedCertificate

/-! Finite QPN with zero middle trits, including singular binary actions. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module DifferenceSpace

theorem no_strict_of_finite_qpn_regular (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (zero : ∀ i, leading I (tritSym i) (mid 0) (mid 0) = 0) :
    ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_finite_qpn_regular_of_full_palette_balance I hw h00
    (no_strict_of_finite_pair_full_palette_qpn_rx_prebucketed_model I hw h00)
    pair mid last ord o hc finite zero

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_finite_qpn_regular
