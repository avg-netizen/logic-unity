import LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroSlices
import LogicUnity.Lanes.AstraC4.SinkLeftBinaryOneSlices

/-! For each fixed left binary digit the weighted routes balance all quadratic
masks separately by tail and all cubic masks jointly across the tails. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

open SinkLeftBinaryZeroRoutes in
/-- The left-binary-zero layout on six variable bits excludes strict orientation
when cubic coefficients are tail-independent and higher coefficients vanish. -/
theorem no_strict_of_sink_left_binary_zero_bit_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelFor I 6 0 (fun _ => true) (sinkPadTerms 6 2)
      (leftContextPadWord (fun _ => [.f]))) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_pad_layout I hw h00 _ _ _ model _ e0 rest valid shape (by simp)
    (SparsePadBalance.covers _ _) _ pos uses positive
  apply List.all_eq_true.mpr
  intro j _
  apply beq_iff_eq.mpr
  have counts := SinkLeftBinaryZeroPacked.balanced_of_buckets SinkLeftBinaryZeroRoutes.chunks
    SinkLeftBinaryZeroPacked.packedChunks SinkLeftBinaryZeroPacked.packedChunks_eq SinkLeftBinaryZeroPacked.bucket_eq j
  rwa [SinkLeftBinaryZeroRoutes.flatten_chunks] at counts

open SinkLeftBinaryOneRoutes in
/-- The left-binary-one layout on six variable bits excludes strict orientation
when cubic coefficients are tail-independent and higher coefficients vanish. -/
theorem no_strict_of_sink_left_binary_one_bit_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelFor I 6 0 (fun _ => true) (sinkPadTerms 6 2)
      (leftContextPadWord (fun _ => [.t]))) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_pad_layout I hw h00 _ _ _ model _ e0 rest valid shape (by simp)
    (SparsePadBalance.covers _ _) _ pos uses positive
  apply List.all_eq_true.mpr
  intro j _
  apply beq_iff_eq.mpr
  have counts := SinkLeftBinaryOnePacked.balanced_of_buckets SinkLeftBinaryOneRoutes.chunks
    SinkLeftBinaryOnePacked.packedChunks SinkLeftBinaryOnePacked.packedChunks_eq SinkLeftBinaryOnePacked.bucket_eq j
  rwa [SinkLeftBinaryOneRoutes.flatten_chunks] at counts

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_sink_left_binary_zero_bit_model
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_sink_left_binary_one_bit_model
