import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes1
import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes2
import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes3
import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes4
import LogicUnity.Lanes.AstraC4.SparsePadBalance

namespace LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBinaryOnePaddedRoutes

def code : PadBitKey → ℕ
  | .offset p _ => bitNumber p
  | .term _ s m => 64 * (2^s.length + bitNumber s - 1) + bitNumber m

def chunks : List (List PadEdge) := [[e0]] ++ chunks1 ++ chunks2 ++ chunks3 ++ chunks4

meta def reduceChunk (t : Lean.Syntax) : Lean.Elab.Tactic.TacticM Unit := do
  let e ← Lean.Elab.Term.elabTermAndSynthesize t none
  let e ← Lean.instantiateMVars e
  Lean.Elab.Tactic.closeMainGoalUsing `reduceChunk fun _ _ => Lean.Meta.reduce e

def packedChunk (d : List PadEdge) :
    List (PadBitKey × ℕ) × List (PadBitKey × ℕ) :=
  (SparsePadBalance.pack code (SparsePadBalance.rowsOf (bitPadTerms 6 2) d PadEdge.src),
   SparsePadBalance.pack code (SparsePadBalance.rowsOf (bitPadTerms 6 2) d PadEdge.dst))

def slice (b : Fin 16) (rows : List (PadBitKey × ℕ)) : List (PadBitKey × ℕ) :=
  SparsePadBalance.pack code (rows.filter (fun p => code p.1 % 16 == b.val))

theorem weight_slice (j : PadBitKey) (rows : List (PadBitKey × ℕ)) :
    keyWeight j (slice ⟨code j % 16, Nat.mod_lt _ (by decide)⟩ rows) = keyWeight j rows := by
  unfold slice
  rw [SparsePadBalance.at_pack_sorted]
  exact SparsePadBalance.keyWeight_filter_of_true j (fun k => code k % 16 == code j % 16) (by simp) rows

theorem balanced_of_buckets (chunks : List (List PadEdge))
    (packedChunks : List (List (PadBitKey × ℕ) × List (PadBitKey × ℕ)))
    (packedChunks_eq : chunks.map packedChunk = packedChunks)
    (bucket_eq : ∀ b, slice b (packedChunks.flatMap Prod.fst) =
      slice b (packedChunks.flatMap Prod.snd))
    (j : PadBitKey) :
    featureTally (bitPadTerms 6 2) chunks.flatten PadEdge.src j =
      featureTally (bitPadTerms 6 2) chunks.flatten PadEdge.dst j := by
  have src : chunks.flatMap (fun data =>
      SparsePadBalance.pack code (SparsePadBalance.rowsOf (bitPadTerms 6 2) data PadEdge.src)) =
      packedChunks.flatMap Prod.fst := by
    rw [← packedChunks_eq, List.flatMap_map]
    rfl
  have dst : chunks.flatMap (fun data =>
      SparsePadBalance.pack code (SparsePadBalance.rowsOf (bitPadTerms 6 2) data PadEdge.dst)) =
      packedChunks.flatMap Prod.snd := by
    rw [← packedChunks_eq, List.flatMap_map]
    rfl
  have srcw := SparsePadBalance.keyWeight_totals j code (bitPadTerms 6 2) chunks PadEdge.src
  have dstw := SparsePadBalance.keyWeight_totals j code (bitPadTerms 6 2) chunks PadEdge.dst
  unfold SparsePadBalance.totals at srcw dstw
  rw [SparsePadBalance.at_pack_sorted, src] at srcw
  rw [SparsePadBalance.at_pack_sorted, dst] at dstw
  have e := congrArg (keyWeight j) (bucket_eq ⟨code j % 16,Nat.mod_lt _ (by decide)⟩)
  rw [weight_slice, weight_slice] at e
  exact srcw.symm.trans (e.trans dstw)

end LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
