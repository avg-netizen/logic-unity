import LogicUnity.Lanes.AstraC4.RegularMiddleSharedData
import LogicUnity.Lanes.AstraC4.SparsePadBalance

namespace LogicUnity.Lanes.AstraC4.SingularMiddleBalanceKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

/- The code sorts the used 3+3 features into 12 bits. Soundness
uses the actual keys throughout, not an assumed injectivity property. -/
def code : RegularMiddleKey → ℕ
  | .tagged c (.offset l r) => 64*c.val + 8*bitNumber l + bitNumber r
  | .tagged c (.tail s l r) => 192 + 64*((2^s.length + bitNumber s)-1) +
      16*c.val + (if bitNumber l = 0 then bitNumber r else 8+bitNumber l)
  | .shared s l r => 2240 + 32*((2^s.length+bitNumber s)-1) +
      3*Nat.log2 (bitNumber l) + Nat.log2 (bitNumber r)

meta def reduceChunk (t : Lean.Syntax) : Lean.Elab.Tactic.TacticM Unit := do
  let e ← Lean.Elab.Term.elabTermAndSynthesize t none
  let e ← Lean.instantiateMVars e
  Lean.Elab.Tactic.closeMainGoalUsing `reduceChunk fun _ _ => Lean.Meta.reduce e

def packedChunk (d : List PadEdge) :
    List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) :=
  (SparsePadBalance.pack code (SparsePadBalance.rowsOf (regularMiddleTerms 3 3) d PadEdge.src),
   SparsePadBalance.pack code (SparsePadBalance.rowsOf (regularMiddleTerms 3 3) d PadEdge.dst))

def slice (b : Fin 16) (rows : List (RegularMiddleKey × ℕ)) : List (RegularMiddleKey × ℕ) :=
  SparsePadBalance.pack code (rows.filter (fun p => code p.1 % 16 == b.val))

theorem weight_slice (j : RegularMiddleKey) (rows : List (RegularMiddleKey × ℕ)) :
    keyWeight j (slice ⟨code j % 16, Nat.mod_lt _ (by decide)⟩ rows) = keyWeight j rows := by
  unfold slice
  rw [SparsePadBalance.at_pack_sorted]
  exact SparsePadBalance.keyWeight_filter_of_true j (fun k => code k % 16 == code j % 16) (by simp) rows

theorem balanced_of_buckets (chunks : List (List PadEdge))
    (packedChunks : List (List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ)))
    (packedChunks_eq : chunks.map packedChunk = packedChunks)
    (bucket_eq : ∀ b, slice b (packedChunks.flatMap Prod.fst) =
      slice b (packedChunks.flatMap Prod.snd))
    (j : RegularMiddleKey) :
    featureTally (regularMiddleTerms 3 3) chunks.flatten PadEdge.src j =
      featureTally (regularMiddleTerms 3 3) chunks.flatten PadEdge.dst j := by
  have src : chunks.flatMap (fun data =>
      SparsePadBalance.pack code (SparsePadBalance.rowsOf (regularMiddleTerms 3 3) data PadEdge.src)) =
      packedChunks.flatMap Prod.fst := by
    change _ = packedChunks.flatMap Prod.fst
    rw [← packedChunks_eq, List.flatMap_map]
    rfl
  have dst : chunks.flatMap (fun data =>
      SparsePadBalance.pack code (SparsePadBalance.rowsOf (regularMiddleTerms 3 3) data PadEdge.dst)) =
      packedChunks.flatMap Prod.snd := by
    change _ = packedChunks.flatMap Prod.snd
    rw [← packedChunks_eq, List.flatMap_map]
    rfl
  have srcw := SparsePadBalance.keyWeight_totals j code (regularMiddleTerms 3 3) chunks PadEdge.src
  have dstw := SparsePadBalance.keyWeight_totals j code (regularMiddleTerms 3 3) chunks PadEdge.dst
  unfold SparsePadBalance.totals at srcw dstw
  rw [SparsePadBalance.at_pack_sorted, src] at srcw
  rw [SparsePadBalance.at_pack_sorted, dst] at dstw
  have e := congrArg (keyWeight j) (bucket_eq ⟨code j % 16,Nat.mod_lt _ (by decide)⟩)
  rw [weight_slice, weight_slice] at e
  exact srcw.symm.trans (e.trans dstw)

end LogicUnity.Lanes.AstraC4.SingularMiddleBalanceKernel
