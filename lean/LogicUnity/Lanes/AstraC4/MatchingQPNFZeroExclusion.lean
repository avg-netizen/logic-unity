import LogicUnity.Lanes.AstraC4.MatchingActualPairPad
import LogicUnity.Lanes.AstraC4.SingletonZeroNeighborPadNPNNFPrebucketedCertificate

/-! The matching QPN end pair is excluded at the f-zero middle profile. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

theorem no_strict_of_matching_qpn_fZero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I pair mid last)
    (matchLast : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (matchPair : (componentMinor I pair .t).mulVecLin=(componentMinor I pair .f).mulVecLin)
    (z : ∀ i, leading I (PadZeroProfile.fZero.letter i) (mid 0) (mid 0)=0) :
    ∀ r, ¬I.StrictlyOrients r := by
  exact no_strict_of_zero_neighbor_pad_npnn_f_prebucketed_model I hw h00
    (qpn_matching_pair_pad_model I pair mid last order matchLast matchPair .fZero z)

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_matching_qpn_fZero
