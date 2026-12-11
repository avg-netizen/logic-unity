import LogicUnity.Lanes.AstraC4.PaddedBitModel
import LogicUnity.Lanes.AstraC4.SourcePaddedRoutes
import LogicUnity.Lanes.AstraC4.SparsePadBalance

/-! Five binary prefix bits, one ternary digit and an arbitrary binary tail.
The 441 routes balance the prefix–trit offsets and every fitted binary mask
of degree at most two for each trit and each nonempty tail. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourcePaddedRoutes

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private def code : PadBitKey → ℕ
  | .offset p c => 3 * bitNumber p + ((c.headD 0).val)
  | .term c s m => 96 + 32 * (16 * ((c.headD 0).val) + 2^s.length + bitNumber s) + bitNumber m
private def chunks : List (List PadEdge) :=
  [[e0], chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10,
   chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21]
private theorem same : SparsePadBalance.totals code (bitPadTerms 5 2) chunks PadEdge.src =
    SparsePadBalance.totals code (bitPadTerms 5 2) chunks PadEdge.dst := by decide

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
  have counts := SparsePadBalance.balanced same j
  rwa [show chunks.flatten = e0 :: rest by rfl] at counts

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_source_padded_bit_model
