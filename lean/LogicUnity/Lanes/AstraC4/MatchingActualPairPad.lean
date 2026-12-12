import LogicUnity.Lanes.AstraC4.NonpersistentPairDeterminants

/-! A matching actual end pair reuses the binary-neighbor pad
balances. Both binary pads act by the same local binary map;
their common difference is zero. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private def binaryPad (i : Fin 3) : Sym := if i=0 then .f else .t

private theorem binaryPad_digit (i : Fin 3) : IsDigit (binaryPad i) := by
  unfold binaryPad
  split <;> trivial

private theorem matching_binary_pair_pad (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4)
    (matchPair : (componentMinor I pair .t).mulVecLin=(componentMinor I pair .f).mulVecLin)
    (i : Fin 3) : EndPairPad I pair (binaryPad i) := by
  by_cases e : i=0
  · simp [binaryPad,e,EndPairPad,matchPair]
  · simp [binaryPad,e,EndPairPad,matchPair]

theorem qpn_matching_pair_pad_model (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I pair mid last)
    (matchLast : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (matchPair : (componentMinor I pair .t).mulVecLin=(componentMinor I pair .f).mulVecLin)
    (a : PadZeroProfile) (za : ∀ i, leading I (a.letter i) (mid 0) (mid 0)=0) :
    PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures .npnn) (zeroNeighborWord .npnn a) := by
  unfold zeroNeighborWord
  apply end_pair_affine_model
  intro i j x l r hl hr
  change word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      ((I.eval [a.letter i,binaryPad j]).submatrix Fin.castSucc Fin.castSucc *ᵥ
        word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0
  simp only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  exact qpn_two_pad_zero I order (a.letter_digit i) (binaryPad_digit j)
    (za i) matchLast (matching_binary_pair_pad I pair matchPair j) x l r hl hr

theorem npq_matching_pair_pad_model (I : MatrixInterp 4)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first mid pair)
    (matchFirst : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    (matchPair : (componentMinor I pair .t).mulVecLin=(componentMinor I pair .f).mulVecLin)
    (a : PadZeroProfile) (za : ∀ i, leading I (a.letter i) (mid 0) (mid 0)=0) :
    PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures .nnpn) (zeroNeighborWord .nnpn a) := by
  unfold zeroNeighborWord
  apply end_pair_affine_model
  intro i j x l r hl hr
  change word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      ((I.eval [binaryPad i,a.letter j]).submatrix Fin.castSucc Fin.castSucc *ᵥ
        word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0
  simp only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  exact npq_two_pad_zero I order (a.letter_digit j) (binaryPad_digit i)
    (za j) matchFirst (matching_binary_pair_pad I pair matchPair i) x l r hl hr

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.qpn_matching_pair_pad_model
#print axioms LogicUnity.Lanes.AstraC4.npq_matching_pair_pad_model
