import LogicUnity.Lanes.AstraC4.RegularMiddlePackedBuckets0
import LogicUnity.Lanes.AstraC4.RegularMiddlePackedBuckets1
import LogicUnity.Lanes.AstraC4.RegularMiddlePackedBuckets2
import LogicUnity.Lanes.AstraC4.RegularMiddlePackedBuckets3

/-! Kernel-checked literal route proof and sparse moment balance. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 RegularMiddleRoutes RegularMiddlePacked

private theorem bucket_eq (b : Fin 16) : slice b packedSource = slice b packedDest := by
  fin_cases b
  · exact bucket0
  · exact bucket1
  · exact bucket2
  · exact bucket3
  · exact bucket4
  · exact bucket5
  · exact bucket6
  · exact bucket7
  · exact bucket8
  · exact bucket9
  · exact bucket10
  · exact bucket11
  · exact bucket12
  · exact bucket13
  · exact bucket14
  · exact bucket15

private theorem same_weight (j : RegularMiddleKey) :
    featureTally (regularMiddleTerms 3 2) chunks.flatten PadEdge.src j =
      featureTally (regularMiddleTerms 3 2) chunks.flatten PadEdge.dst j := by
  have src : chunks.flatMap (fun data =>
      SparsePadBalance.pack code (SparsePadBalance.rowsOf (regularMiddleTerms 3 2) data PadEdge.src)) =
      packedSource := by
    change _ = packedChunks.flatMap Prod.fst
    rw [← packedChunks_eq, List.flatMap_map]
    rfl
  have dst : chunks.flatMap (fun data =>
      SparsePadBalance.pack code (SparsePadBalance.rowsOf (regularMiddleTerms 3 2) data PadEdge.dst)) =
      packedDest := by
    change _ = packedChunks.flatMap Prod.snd
    rw [← packedChunks_eq, List.flatMap_map]
    rfl
  have srcw := SparsePadBalance.keyWeight_totals j code (regularMiddleTerms 3 2) chunks PadEdge.src
  have dstw := SparsePadBalance.keyWeight_totals j code (regularMiddleTerms 3 2) chunks PadEdge.dst
  unfold SparsePadBalance.totals at srcw dstw
  rw [SparsePadBalance.at_pack_sorted, src] at srcw
  rw [SparsePadBalance.at_pack_sorted, dst] at dstw
  have e := congrArg (keyWeight j) (bucket_eq ⟨code j % 16,Nat.mod_lt _ (by decide)⟩)
  rw [weight_slice, weight_slice] at e
  exact srcw.symm.trans (e.trans dstw)

theorem no_strict_of_regular_middle_model (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelFor I 5 1 (fun _ => true) (regularMiddleTerms 3 2) (regularMiddleWord 3)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_pad_layout I hw h00 _ _ _ model _ e0 rest valid shape (by simp)
    (SparsePadBalance.covers _ _) _ pos covers positive
  apply List.all_eq_true.mpr
  intro j _
  exact beq_iff_eq.mpr (by simpa only [flatten_chunks] using same_weight j)

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_regular_middle_model
