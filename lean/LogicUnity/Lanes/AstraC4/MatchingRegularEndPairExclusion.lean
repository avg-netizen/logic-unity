import LogicUnity.Lanes.AstraC4.MatchingActualPairPad
import LogicUnity.Lanes.AstraC4.SingletonZeroNeighborPadNPNNRCertificate
import LogicUnity.Lanes.AstraC4.SingletonZeroNeighborPadNNPNRPrebucketedCertificate

/-! Both placements of a matching two-state end component are
excluded for the regular middle-zero profile by kernel-checked balances. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

theorem no_strict_of_matching_qpn_regular (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I pair mid last)
    (matchLast : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (matchPair : (componentMinor I pair .t).mulVecLin=(componentMinor I pair .f).mulVecLin)
    (z : ∀ i, leading I (PadZeroProfile.regular.letter i) (mid 0) (mid 0)=0) :
    ∀ r, ¬I.StrictlyOrients r := by
  exact no_strict_of_zero_neighbor_pad_npnn_r_model I hw h00
    (qpn_matching_pair_pad_model I pair mid last order matchLast matchPair .regular z)

theorem no_strict_of_matching_npq_regular (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first mid pair)
    (matchFirst : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    (matchPair : (componentMinor I pair .t).mulVecLin=(componentMinor I pair .f).mulVecLin)
    (z : ∀ i, leading I (PadZeroProfile.regular.letter i) (mid 0) (mid 0)=0) :
    ∀ r, ¬I.StrictlyOrients r := by
  exact no_strict_of_zero_neighbor_pad_nnpn_r_prebucketed_model I hw h00
    (npq_matching_pair_pad_model I first mid pair order matchFirst matchPair .regular z)

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_matching_qpn_regular
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_matching_npq_regular
