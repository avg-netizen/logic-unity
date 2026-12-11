import LogicUnity.Lanes.AstraC4.SingletonZeroNeighborNumericKernel

/-! The injection-and-bucket balance check is uniform over the
affine feature list; only the route renderer fixes the pad positions. -/
namespace LogicUnity.Lanes.AstraC4.GenericNumericPadKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3
open SingletonZeroNeighborNumericKernel

private def numericFeatures (features : PadPoint→List (ZeroNeighborKey×ℕ)) (e : PadPoint) : NatRows :=
  (features e).map (fun p=>(keyTag p.1,p.2))

private theorem weight_numericFeatures (features : PadPoint→List (ZeroNeighborKey×ℕ)) (e : PadPoint) (j : ZeroNeighborKey) :
    keyWeight (keyTag j) (numericFeatures features e)=keyWeight j (features e) := by
  simp only [numericFeatures,keyWeight,List.map_map,Function.comp_def,keyTag_injective.eq_iff]

def packedFeatureChunk (features : PadPoint→List (ZeroNeighborKey×ℕ)) (d : List PadEdge) : NatRows × NatRows :=
  (packNat (SparsePadBalance.rowsOf (numericFeatures features) d PadEdge.src),
   packNat (SparsePadBalance.rowsOf (numericFeatures features) d PadEdge.dst))

private theorem weight_rows (j : ℕ) (features : PadPoint→NatRows) (d : List PadEdge) (s : PadEdge→PadPoint) :
    keyWeight j (SparsePadBalance.rowsOf features d s)=featureTally features d s j := by
  have h := SparsePadBalance.keyWeight_totals j id features [d] s
  simpa only [SparsePadBalance.totals,SparsePadBalance.at_pack_sorted,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.flatten_cons,List.flatten_nil] using h

private theorem weight_flatMap {α : Type} (j : ℕ) (chunks : List α) (f : α→NatRows) :
    keyWeight j (chunks.flatMap f)=(chunks.map fun c=>keyWeight j (f c)).sum := by
  induction chunks with
  | nil=>rfl
  | cons c cs ih=>simpa [keyWeight] using congrArg (keyWeight j (f c)+·) ih

private theorem weight_chunks (features : PadPoint→List (ZeroNeighborKey×ℕ)) (chunks : List (List PadEdge))
    (s : PadEdge→PadPoint) (j : ZeroNeighborKey) :
    keyWeight (keyTag j) (chunks.flatMap (fun d=>packNat (SparsePadBalance.rowsOf (numericFeatures features) d s)))=
      featureTally (features) chunks.flatten s j := by
  simp only [weight_flatMap,weight_packNat,weight_rows,featureTally,weight_numericFeatures]
  simp [List.map_flatten,Function.comp_def]

theorem weight_packedFeatureChunk_src (features : PadPoint→List (ZeroNeighborKey×ℕ))
    (chunks : List (List PadEdge)) (j : ZeroNeighborKey) :
    keyWeight (keyTag j) ((chunks.map (packedFeatureChunk features)).flatMap Prod.fst)=
      featureTally features chunks.flatten PadEdge.src j := by
  rw [List.flatMap_map]
  exact weight_chunks features chunks PadEdge.src j

theorem weight_packedFeatureChunk_dst (features : PadPoint→List (ZeroNeighborKey×ℕ))
    (chunks : List (List PadEdge)) (j : ZeroNeighborKey) :
    keyWeight (keyTag j) ((chunks.map (packedFeatureChunk features)).flatMap Prod.snd)=
      featureTally features chunks.flatten PadEdge.dst j := by
  rw [List.flatMap_map]
  exact weight_chunks features chunks PadEdge.dst j

theorem balanced_of_numeric_features_buckets (features : PadPoint→List (ZeroNeighborKey×ℕ)) (chunks : List (List PadEdge))
    (packed : List (NatRows × NatRows)) (eq : chunks.map (packedFeatureChunk features)=packed)
    (checks : ∀ b, numericSlice b (packed.flatMap Prod.fst)=numericSlice b (packed.flatMap Prod.snd))
    (j : ZeroNeighborKey) :
    featureTally (features) chunks.flatten PadEdge.src j =
      featureTally (features) chunks.flatten PadEdge.dst j := by
  have src := weight_chunks features chunks PadEdge.src j
  have dst := weight_chunks features chunks PadEdge.dst j
  rw [←eq] at checks
  simp only [List.flatMap_map,Function.comp_def,packedNumericChunk] at checks
  have H := congrArg (keyWeight (keyTag j)) (checks ⟨keyTag j%32,Nat.mod_lt _ (by decide)⟩)
  rw [weight_numericSlice,weight_numericSlice] at H
  exact src.symm.trans (H.trans dst)

end LogicUnity.Lanes.AstraC4.GenericNumericPadKernel

#print axioms LogicUnity.Lanes.AstraC4.GenericNumericPadKernel.balanced_of_numeric_features_buckets
