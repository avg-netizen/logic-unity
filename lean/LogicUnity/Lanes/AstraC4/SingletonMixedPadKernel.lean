import LogicUnity.Lanes.AstraC4.SingletonMixedPadModel
import LogicUnity.Lanes.AstraC4.SingletonTwoPadKernel

/-! After fixing a bucket’s five low bits, sort by the quotient.
The shared 12-bit sorter now sees all remaining pad-tag bits. The
soundness theorem still compares actual tagged keys. -/
namespace LogicUnity.Lanes.AstraC4.SingletonMixedPadKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

def coeffCode : SingletonAffineKey → ℕ
  | .offset l r => 8*bitNumber l + bitNumber r
  | .tail s l r => 32*(2^s.length + bitNumber s) + 8*bitNumber l + bitNumber r

def code (k : SingletonMixedPadKey) : ℕ :=
  1024*SingletonTwoPadKernel.padCode k.1+coeffCode k.2

meta def reduceChunk (t : Lean.Syntax) : Lean.Elab.Tactic.TacticM Unit :=
  SingletonTwoPadKernel.reduceChunk t

def packedChunk (d : List PadEdge) :
    List (SingletonMixedPadKey × ℕ) × List (SingletonMixedPadKey × ℕ) :=
  (SparsePadBalance.pack code (SparsePadBalance.rowsOf singletonMixedPadFeatures d PadEdge.src),
   SparsePadBalance.pack code (SparsePadBalance.rowsOf singletonMixedPadFeatures d PadEdge.dst))

def fullSlice (b : Fin 32) (rows : List (SingletonMixedPadKey × ℕ)) : List (SingletonMixedPadKey × ℕ) :=
  SparsePadBalance.pack (fun k=>code k / 32) (rows.filter (fun p => code p.1 % 32 == b.val))

theorem weight_fullSlice (j : SingletonMixedPadKey) (rows : List (SingletonMixedPadKey × ℕ)) :
    keyWeight j (fullSlice ⟨code j % 32, Nat.mod_lt _ (by decide)⟩ rows) = keyWeight j rows := by
  unfold fullSlice
  rw [SparsePadBalance.at_pack_sorted]
  exact SparsePadBalance.keyWeight_filter_of_true j (fun k => code k % 32 == code j % 32) (by simp) rows

theorem balanced_of_full_buckets (chunks : List (List PadEdge))
    (packedChunks : List (List (SingletonMixedPadKey × ℕ) × List (SingletonMixedPadKey × ℕ)))
    (packedChunks_eq : chunks.map packedChunk = packedChunks)
    (bucket_eq : ∀ b, fullSlice b (packedChunks.flatMap Prod.fst) =
      fullSlice b (packedChunks.flatMap Prod.snd))
    (j : SingletonMixedPadKey) :
    featureTally singletonMixedPadFeatures chunks.flatten PadEdge.src j =
      featureTally singletonMixedPadFeatures chunks.flatten PadEdge.dst j := by
  have src : chunks.flatMap (fun data =>
      SparsePadBalance.pack code (SparsePadBalance.rowsOf singletonMixedPadFeatures data PadEdge.src)) =
      packedChunks.flatMap Prod.fst := by
    change _ = packedChunks.flatMap Prod.fst
    rw [← packedChunks_eq, List.flatMap_map]
    rfl
  have dst : chunks.flatMap (fun data =>
      SparsePadBalance.pack code (SparsePadBalance.rowsOf singletonMixedPadFeatures data PadEdge.dst)) =
      packedChunks.flatMap Prod.snd := by
    change _ = packedChunks.flatMap Prod.snd
    rw [← packedChunks_eq, List.flatMap_map]
    rfl
  have srcw := SparsePadBalance.keyWeight_totals j code singletonMixedPadFeatures chunks PadEdge.src
  have dstw := SparsePadBalance.keyWeight_totals j code singletonMixedPadFeatures chunks PadEdge.dst
  unfold SparsePadBalance.totals at srcw dstw
  rw [SparsePadBalance.at_pack_sorted, src] at srcw
  rw [SparsePadBalance.at_pack_sorted, dst] at dstw
  have e := congrArg (keyWeight j) (bucket_eq ⟨code j % 32,Nat.mod_lt _ (by decide)⟩)
  rw [weight_fullSlice, weight_fullSlice] at e
  exact srcw.symm.trans (e.trans dstw)

end LogicUnity.Lanes.AstraC4.SingletonMixedPadKernel
