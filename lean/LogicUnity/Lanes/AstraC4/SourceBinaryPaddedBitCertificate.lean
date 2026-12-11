import LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes1
import LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes2
import LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes3
import LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes4
import LogicUnity.Lanes.AstraC4.SparsePadBalance

/-! Weighted marked derivations whose endpoints have six free prefix bits, a
fixed binary zero, and up to five binary tail bits. The certificate cancels the
empty-tail offsets and all fitted bit masks of degree at most two. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBinaryPaddedRoutes

set_option maxRecDepth 100000

private def code : PadBitKey → ℕ
  | .offset p _ => bitNumber p
  | .term _ s m => 64 * (2^s.length + bitNumber s - 1) + bitNumber m

private def chunks : List (List PadEdge) := [[e0]] ++ chunks1 ++ chunks2 ++ chunks3 ++ chunks4

private def rest : List PadEdge := (chunks1 ++ chunks2 ++ chunks3 ++ chunks4).flatten

private theorem valid : (e0 :: rest).all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by
  simp only [rest, List.flatten_append, List.all_append, List.all_cons, Bool.and_self,
    valid0, valid1, valid2, valid3, valid4]

private theorem shape : (e0 :: rest).all (goodShape 6 0) = true := by
  simp only [rest, List.flatten_append, List.all_append, List.all_cons, Bool.and_self,
    shape0, shape1, shape2, shape3, shape4]

set_option maxHeartbeats 50000000 in
private theorem same : SparsePadBalance.totals code (bitPadTerms 6 2) chunks PadEdge.src =
    SparsePadBalance.totals code (bitPadTerms 6 2) chunks PadEdge.dst := by decide +kernel

/-- A quadratic binary-prefix model with a fixed binary-zero pad on six free
prefix bits precludes strict orientation of every rule. -/
theorem no_strict_of_source_binary_padded_bit_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelFor I 6 0 (fun _ => true) (bitPadTerms 6 2) fixedBinaryZeroPadWord) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_pad_layout I hw h00 _ _ _ model _ e0 rest valid shape (by simp)
    (SparsePadBalance.covers _ _) _ pos uses positive
  apply List.all_eq_true.mpr
  intro j _
  apply beq_iff_eq.mpr
  have counts := SparsePadBalance.balanced same j
  rwa [show chunks.flatten = e0 :: rest by rfl] at counts

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_source_binary_padded_bit_model
