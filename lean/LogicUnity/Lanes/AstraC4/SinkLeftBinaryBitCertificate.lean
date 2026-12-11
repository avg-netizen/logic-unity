import LogicUnity.Lanes.AstraC4.SinkPaddedBitModel
import LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroRoutes
import LogicUnity.Lanes.AstraC4.SinkLeftBinaryOneRoutes
import LogicUnity.Lanes.AstraC4.SparsePadBalance

/-! For each fixed left binary digit the weighted routes balance all quadratic
masks separately by tail and all cubic masks jointly across the tails. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def code : SinkPadKey → ℕ
  | .bias _ m => bitNumber m
  | .term _ s m => 64 * (2^s.length + bitNumber s) + bitNumber m

private theorem balancedZero :
    SparsePadBalance.totals code (sinkPadTerms 6 2) SinkLeftBinaryZeroRoutes.chunks PadEdge.src =
    SparsePadBalance.totals code (sinkPadTerms 6 2) SinkLeftBinaryZeroRoutes.chunks PadEdge.dst := by
  decide +kernel

private theorem balancedOne :
    SparsePadBalance.totals code (sinkPadTerms 6 2) SinkLeftBinaryOneRoutes.chunks PadEdge.src =
    SparsePadBalance.totals code (sinkPadTerms 6 2) SinkLeftBinaryOneRoutes.chunks PadEdge.dst := by
  decide +kernel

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
  have counts := SparsePadBalance.balanced balancedZero j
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
  have counts := SparsePadBalance.balanced balancedOne j
  rwa [SinkLeftBinaryOneRoutes.flatten_chunks] at counts

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_sink_left_binary_zero_bit_model
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_sink_left_binary_one_bit_model
