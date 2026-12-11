import LogicUnity.Lanes.AstraC4.SourceBothSingularPaddedRoutes
import LogicUnity.Lanes.AstraC4.SparsePadBalance

/-! The 145 weighted derivations have four free prefix bits, binary zero
followed by one ternary digit, and up to three binary tail bits. The route
data balance the offsets at the empty tail and all fitted masks of degree
at most one. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBothSingularPaddedRoutes

set_option maxRecDepth 100000

private def tritCode (c : List (Fin 3)) : ℕ := (c.headD 0).val

private def code : PadBitKey → ℕ
  | .offset p c => 16 * tritCode c + bitNumber p
  | .term c s m =>
    let tailCode := 2^s.length + bitNumber s - 2
    48 + 16 * (14 * tritCode c + tailCode) + bitNumber m

private def data : List (List PadEdge) := [e0] :: chunks

private theorem routes_valid : (e0 :: chunks.flatten).all
    (goodPadEdgeFor (rightContextPadWord sourceBothSingularPad)) = true := by
  simp only [List.all_cons, valid0, valid, Bool.and_self]

private theorem routes_shape : (e0 :: chunks.flatten).all (goodShape 4 1) = true := by
  simp only [List.all_cons, shape0, shape, Bool.and_self]

set_option maxHeartbeats 50000000 in
private theorem same : SparsePadBalance.totals code (bitPadTerms 4 1) data PadEdge.src =
    SparsePadBalance.totals code (bitPadTerms 4 1) data PadEdge.dst := by decide +kernel

/-- A linear binary-prefix model on four free bits with a binary zero and one
trit between prefix and tail precludes strict orientation of any rule. -/
theorem no_strict_of_source_both_singular_padded_bit_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelFor I 4 1 (fun _ => true) (bitPadTerms 4 1)
      (rightContextPadWord sourceBothSingularPad)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_pad_layout I hw h00 _ _ _ model _ e0 chunks.flatten routes_valid routes_shape
    (by simp) (SparsePadBalance.covers _ _) _ pos uses positive
  apply List.all_eq_true.mpr
  intro j _
  apply beq_iff_eq.mpr
  have counts := SparsePadBalance.balanced same j
  rwa [show data.flatten = e0 :: chunks.flatten by rfl] at counts

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_source_both_singular_padded_bit_model
