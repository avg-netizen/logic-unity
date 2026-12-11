import LogicUnity.Lanes.AstraC4.SinkMiddlePaddedRoutes1
import LogicUnity.Lanes.AstraC4.SinkMiddlePaddedRoutes2
import LogicUnity.Lanes.AstraC4.SparsePadBalance

/-! The 302 weighted marked derivations have six free prefix bits, the
fixed ternary pad `11`, and up to six binary tail bits. The certificate
cancels the empty-tail offsets and all fitted bit masks of degree at most one. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SinkMiddlePaddedRoutes

set_option maxRecDepth 100000

private def code : PadBitKey → ℕ
  | .offset p _ => bitNumber p
  | .term _ s m =>
    let digit := bitNumber m
    64 + 7 * (2^s.length + bitNumber s - 2) + (if digit = 0 then 0 else digit.log2 + 1)

private def chunks : List (List PadEdge) := [[e0]] ++ chunks1 ++ chunks2

private def rest : List PadEdge := (chunks1 ++ chunks2).flatten

private theorem valid : (e0 :: rest).all goodPadEdge = true := by
  simp only [rest, List.flatten_append, List.all_append, List.all_cons, Bool.and_self,
    valid0, valid1, valid2]

private theorem shape : (e0 :: rest).all (goodShape 6 2) = true := by
  simp only [rest, List.flatten_append, List.all_append, List.all_cons, Bool.and_self,
    shape0, shape1, shape2]

private theorem allowed :
    (e0 :: rest).all (fun e => (e.src.trits == [1, 1]) && (e.dst.trits == [1, 1])) = true := by
  simp only [rest, List.flatten_append, List.all_append, List.all_cons, Bool.and_self,
    allowed0, allowed1, allowed2]

set_option maxHeartbeats 50000000 in
private theorem same : SparsePadBalance.totals code (bitPadTerms 6 1) chunks PadEdge.src =
    SparsePadBalance.totals code (bitPadTerms 6 1) chunks PadEdge.dst := by decide +kernel

/-- A linear binary-prefix model with two fixed middle trits on six free
prefix bits precludes strict orientation of every rule. -/
theorem no_strict_of_sink_middle_padded_bit_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelWith I 6 2 (fun e => e.trits == [1, 1]) (bitPadTerms 6 1)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_pad_features I hw h00 _ _ model _ e0 rest valid shape allowed
    (SparsePadBalance.covers _ _) _ pos uses positive
  apply List.all_eq_true.mpr
  intro j _
  apply beq_iff_eq.mpr
  have counts := SparsePadBalance.balanced same j
  rwa [show chunks.flatten = e0 :: rest by rfl] at counts

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_sink_middle_padded_bit_model
