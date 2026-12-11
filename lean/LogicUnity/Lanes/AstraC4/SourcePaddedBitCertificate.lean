import LogicUnity.Lanes.AstraC4.SourcePaddedBuckets3

/-! Five binary prefix bits, one ternary digit and an arbitrary binary tail.
The 441 routes balance the prefix–trit offsets and every fitted binary mask
of degree at most two for each trit and each nonempty tail. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourcePaddedRoutes SourcePaddedKernel

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private theorem bucket_eq (b : Fin 16) : slice b packedSource = slice b packedDest := by
  fin_cases b
  · exact bucket0
  · exact bucket1
  · exact bucket2
  · exact bucket3
  · exact bucket4
  · exact bucket5
  · exact bucket6
  · exact bucket7
  · exact bucket8
  · exact bucket9
  · exact bucket10
  · exact bucket11
  · exact bucket12
  · exact bucket13
  · exact bucket14
  · exact bucket15

/-- A marked, ternary-padded bit model of degree two on five prefix bits
precludes strict orientation of each rule. -/
theorem no_strict_of_source_padded_bit_model (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) (model : PadModelWith I 5 1 (fun _ => true) (bitPadTerms 5 2)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_pad_features I hw h00 _ _ model _ e0 rest valid shape (by simp)
    (SparsePadBalance.covers _ _) _ pos uses positive
  apply List.all_eq_true.mpr
  intro j _
  apply beq_iff_eq.mpr
  have counts := balanced_of_buckets chunks packedChunks packedChunks_eq bucket_eq j
  rwa [show chunks.flatten = e0 :: rest by rfl] at counts

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_source_padded_bit_model
