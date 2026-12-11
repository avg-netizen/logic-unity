import LogicUnity.Lanes.AstraC4.SinkBinaryZeroMiddlePaddedRoutes
import LogicUnity.Lanes.AstraC4.SinkBinaryOneMiddlePaddedRoutes
import LogicUnity.Lanes.AstraC4.SparsePadBalance

/-! The binary-zero and binary-one pads followed by the middle trit
each admit a weighted obstruction at binary-prefix degree one. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

set_option maxRecDepth 100000

private def code : PadBitKey → ℕ
  | .offset p _ => bitNumber p
  | .term _ s m =>
    let digit := bitNumber m
    64 + 7 * (2^s.length + bitNumber s - 2) + (if digit = 0 then 0 else digit.log2 + 1)

namespace SinkBinaryZeroMiddlePaddedRoutes

set_option maxHeartbeats 50000000 in
private theorem same : SparsePadBalance.totals code (bitPadTerms 6 1) chunks PadEdge.src =
    SparsePadBalance.totals code (bitPadTerms 6 1) chunks PadEdge.dst := by decide +kernel

end SinkBinaryZeroMiddlePaddedRoutes

namespace SinkBinaryOneMiddlePaddedRoutes

set_option maxHeartbeats 50000000 in
private theorem same : SparsePadBalance.totals code (bitPadTerms 5 1) chunks PadEdge.src =
    SparsePadBalance.totals code (bitPadTerms 5 1) chunks PadEdge.dst := by decide +kernel

end SinkBinaryOneMiddlePaddedRoutes

open SinkBinaryZeroMiddlePaddedRoutes in
/-- Six free prefix bits and binary zero followed by ternary one obstruct
strict orientation when the corresponding prefix degree is at most one. -/
theorem no_strict_of_sink_binary_zero_middle_padded_bit_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelFor I 6 0 (fun _ => true) (bitPadTerms 6 1)
      (rightContextPadWord sinkBinaryZeroMiddlePad)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_pad_layout I hw h00 _ _ _ model _ e0 rest valid shape (by simp)
    (SparsePadBalance.covers _ _) _ pos uses positive
  apply List.all_eq_true.mpr
  intro j _
  apply beq_iff_eq.mpr
  have counts := SparsePadBalance.balanced same j
  rwa [flatten_chunks] at counts

open SinkBinaryOneMiddlePaddedRoutes in
/-- Five free prefix bits and binary one followed by ternary one obstruct
strict orientation when the corresponding prefix degree is at most one. -/
theorem no_strict_of_sink_binary_one_middle_padded_bit_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelFor I 5 0 (fun _ => true) (bitPadTerms 5 1)
      (rightContextPadWord sinkBinaryOneMiddlePad)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_pad_layout I hw h00 _ _ _ model _ e0 rest valid shape (by simp)
    (SparsePadBalance.covers _ _) _ pos uses positive
  apply List.all_eq_true.mpr
  intro j _
  apply beq_iff_eq.mpr
  have counts := SparsePadBalance.balanced same j
  rwa [flatten_chunks] at counts

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_sink_binary_zero_middle_padded_bit_model
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_sink_binary_one_middle_padded_bit_model
