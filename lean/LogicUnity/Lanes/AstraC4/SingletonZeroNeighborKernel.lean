import LogicUnity.Lanes.AstraC4.SingletonZeroNeighborPad
import LogicUnity.Lanes.AstraC4.SingletonTwoPadKernel

/-! After fixing a bucket’s five low bits, sort by the quotient.
The shared 12-bit sorter now sees all remaining pad-tag bits. The
soundness theorem still compares actual tagged keys. -/
namespace LogicUnity.Lanes.AstraC4.SingletonZeroNeighborKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

def coeffCode : SingletonAffineKey → ℕ
  | .offset l r => 8*bitNumber l + bitNumber r
  | .tail s l r => 64*(2^s.length + bitNumber s) + 8*bitNumber l + bitNumber r

def code (k : ZeroNeighborKey) : ℕ :=
  2048*SingletonTwoPadKernel.padCode k.1+coeffCode k.2

meta def reduceChunk (t : Lean.Syntax) : Lean.Elab.Tactic.TacticM Unit :=
  SingletonTwoPadKernel.reduceChunk t

def packedChunk (side : ZeroNeighborSide) (d : List PadEdge) :
    List (ZeroNeighborKey × ℕ) × List (ZeroNeighborKey × ℕ) :=
  (SparsePadBalance.pack code (SparsePadBalance.rowsOf (zeroNeighborFeatures side) d PadEdge.src),
   SparsePadBalance.pack code (SparsePadBalance.rowsOf (zeroNeighborFeatures side) d PadEdge.dst))

def fullSlice (b : Fin 32) (rows : List (ZeroNeighborKey × ℕ)) : List (ZeroNeighborKey × ℕ) :=
  SparsePadBalance.pack (fun k=>code k / 32) (rows.filter (fun p => code p.1 % 32 == b.val))

theorem weight_fullSlice (j : ZeroNeighborKey) (rows : List (ZeroNeighborKey × ℕ)) :
    keyWeight j (fullSlice ⟨code j % 32, Nat.mod_lt _ (by decide)⟩ rows) = keyWeight j rows := by
  unfold fullSlice
  rw [SparsePadBalance.at_pack_sorted]
  exact SparsePadBalance.keyWeight_filter_of_true j (fun k => code k % 32 == code j % 32) (by simp) rows

theorem balanced_of_full_buckets (side : ZeroNeighborSide) (chunks : List (List PadEdge))
    (packedChunks : List (List (ZeroNeighborKey × ℕ) × List (ZeroNeighborKey × ℕ)))
    (packedChunks_eq : chunks.map (packedChunk side) = packedChunks)
    (bucket_eq : ∀ b, fullSlice b (packedChunks.flatMap Prod.fst) =
      fullSlice b (packedChunks.flatMap Prod.snd))
    (j : ZeroNeighborKey) :
    featureTally (zeroNeighborFeatures side) chunks.flatten PadEdge.src j =
      featureTally (zeroNeighborFeatures side) chunks.flatten PadEdge.dst j := by
  have src : chunks.flatMap (fun data =>
      SparsePadBalance.pack code (SparsePadBalance.rowsOf (zeroNeighborFeatures side) data PadEdge.src)) =
      packedChunks.flatMap Prod.fst := by
    change _ = packedChunks.flatMap Prod.fst
    rw [← packedChunks_eq, List.flatMap_map]
    rfl
  have dst : chunks.flatMap (fun data =>
      SparsePadBalance.pack code (SparsePadBalance.rowsOf (zeroNeighborFeatures side) data PadEdge.dst)) =
      packedChunks.flatMap Prod.snd := by
    change _ = packedChunks.flatMap Prod.snd
    rw [← packedChunks_eq, List.flatMap_map]
    rfl
  have srcw := SparsePadBalance.keyWeight_totals j code (zeroNeighborFeatures side) chunks PadEdge.src
  have dstw := SparsePadBalance.keyWeight_totals j code (zeroNeighborFeatures side) chunks PadEdge.dst
  unfold SparsePadBalance.totals at srcw dstw
  rw [SparsePadBalance.at_pack_sorted, src] at srcw
  rw [SparsePadBalance.at_pack_sorted, dst] at dstw
  have e := congrArg (keyWeight j) (bucket_eq ⟨code j % 32,Nat.mod_lt _ (by decide)⟩)
  rw [weight_fullSlice, weight_fullSlice] at e
  exact srcw.symm.trans (e.trans dstw)

end LogicUnity.Lanes.AstraC4.SingletonZeroNeighborKernel
