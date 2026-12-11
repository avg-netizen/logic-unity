import LogicUnity.Lanes.AstraC4.SinkPaddedBitModel
import LogicUnity.Lanes.AstraC4.SinkPaddedRoutes
import LogicUnity.Lanes.AstraC4.SparsePadBalance

/-! The 599 weighted routes balance quadratic binary masks separately for
 each trit and tail, and cubic masks jointly across all tails of each trit. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SinkPaddedRoutes

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def code : SinkPadKey → ℕ
  | .bias c m => 32 * (c.headD 0).val + bitNumber m
  | .term c s m => 96 + 32 * (16 * (c.headD 0).val + 2^s.length + bitNumber s) + bitNumber m

private theorem same : SparsePadBalance.totals code (sinkPadTerms 5 2) chunks PadEdge.src =
    SparsePadBalance.totals code (sinkPadTerms 5 2) chunks PadEdge.dst := by decide

/-- The left-trit layout on five binary bits excludes strict orientation
when quadratic coefficients may depend on the tail and cubic coefficients agree across tails. -/
theorem no_strict_of_sink_padded_bit_model (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelFor I 5 1 (fun _ => true) (sinkPadTerms 5 2) leftTritPadWord) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_pad_layout I hw h00 _ _ _ model _ e0 rest valid shape (by simp)
    (SparsePadBalance.covers _ _) _ pos uses positive
  apply List.all_eq_true.mpr
  intro j _
  apply beq_iff_eq.mpr
  have counts := SparsePadBalance.balanced same j
  rwa [flatten_chunks] at counts

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_sink_padded_bit_model
