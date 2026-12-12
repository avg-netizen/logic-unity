import LogicUnity.Lanes.AstraC4.TwoSidedUpperUpperTritRoutes
import LogicUnity.Lanes.AstraC4.TwoSidedLowerUpperTritRoutes
import LogicUnity.Lanes.AstraC4.TwoSidedUpperLowerTritRoutes
import LogicUnity.Lanes.AstraC4.SparsePadBalance

/-! Three marked degree-one obstructions for paired ternary pads. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

set_option maxRecDepth 100000

private def tritPair (c : List (Fin 3)) : ℕ :=
  c.foldl (fun n a => 3 * n + a.val) 0

private def code : PadBitKey → ℕ
  | .offset p c => 32 * tritPair c + bitNumber p
  | .term c s m =>
    let digit := bitNumber m
    288 + 6 * (30 * tritPair c + (2 ^ s.length + bitNumber s - 2)) +
      (if digit = 0 then 0 else digit.log2 + 1)

private theorem two_sided_obstruction (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {k : ℕ} {allow : PadPoint → Bool}
    (model : PadModelFor I k 2 allow (bitPadTerms k 1) twoSidedTritPadWord)
    (e0 : PadEdge) (rest : List PadEdge) (chunks : List (List PadEdge))
    (flatten : chunks.flatten = e0 :: rest)
    (valid : (e0 :: rest).all (goodPadEdgeFor twoSidedTritPadWord) = true)
    (shape : (e0 :: rest).all (goodShape k 2) = true)
    (admitted : (e0 :: rest).all (fun e => allow e.src && allow e.dst) = true)
    (same : SparsePadBalance.totals code (bitPadTerms k 1) chunks PadEdge.src =
      SparsePadBalance.totals code (bitPadTerms k 1) chunks PadEdge.dst)
    (pos : Rule → ℕ) (uses : ∀ r, (r, pos r) ∈ e0.path) (positive : 0 < e0.weight) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_pad_layout I hw h00 allow _ _ model _ e0 rest valid shape admitted
    (SparsePadBalance.covers _ _) _ pos uses positive
  apply List.all_eq_true.mpr
  intro j _
  apply beq_iff_eq.mpr
  have counts := SparsePadBalance.balanced same j
  rwa [flatten] at counts

namespace TwoSidedLowerUpperTritRoutes

set_option maxHeartbeats 60000000 in
private theorem same : SparsePadBalance.totals code (bitPadTerms 3 1) chunks PadEdge.src =
    SparsePadBalance.totals code (bitPadTerms 3 1) chunks PadEdge.dst := by decide +kernel

end TwoSidedLowerUpperTritRoutes

namespace TwoSidedUpperUpperTritRoutes

set_option maxHeartbeats 60000000 in
private theorem same : SparsePadBalance.totals code (bitPadTerms 4 1) chunks PadEdge.src =
    SparsePadBalance.totals code (bitPadTerms 4 1) chunks PadEdge.dst := by decide +kernel

end TwoSidedUpperUpperTritRoutes

namespace TwoSidedUpperLowerTritRoutes

set_option maxHeartbeats 60000000 in
private theorem same : SparsePadBalance.totals code (bitPadTerms 5 1) chunks PadEdge.src =
    SparsePadBalance.totals code (bitPadTerms 5 1) chunks PadEdge.dst := by decide +kernel

end TwoSidedUpperLowerTritRoutes

open TwoSidedLowerUpperTritRoutes in
/-- Left trits zero and one, with right trits one and two, suffice. -/
theorem no_strict_of_lower_upper_trit_bit_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelFor I 3 2 allow (bitPadTerms 3 1) twoSidedTritPadWord) :
    ∀ r, ¬ I.StrictlyOrients r :=
  two_sided_obstruction I hw h00 model e0 rest chunks flatten_chunks valid shape admitted
    same pos uses positive

open TwoSidedUpperUpperTritRoutes in
/-- Trits one and two on both sides suffice. -/
theorem no_strict_of_upper_upper_trit_bit_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelFor I 4 2 allow (bitPadTerms 4 1) twoSidedTritPadWord) :
    ∀ r, ¬ I.StrictlyOrients r :=
  two_sided_obstruction I hw h00 model e0 rest chunks flatten_chunks valid shape admitted
    same pos uses positive

open TwoSidedUpperLowerTritRoutes in
/-- Left trits one and two, with right trits zero and one, suffice. -/
theorem no_strict_of_upper_lower_trit_bit_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelFor I 5 2 allow (bitPadTerms 5 1) twoSidedTritPadWord) :
    ∀ r, ¬ I.StrictlyOrients r :=
  two_sided_obstruction I hw h00 model e0 rest chunks flatten_chunks valid shape admitted
    same pos uses positive

end LogicUnity.Lanes.AstraC4
