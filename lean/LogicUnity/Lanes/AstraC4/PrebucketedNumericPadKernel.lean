import LogicUnity.Lanes.AstraC4.GenericNumericPadKernel
import Mathlib.Data.List.GetD

/-! Check the routing to every small bucket at the route-chunk level.
The final comparison handles only that bucket's already selected rows,
not a fresh reduction of the complete certificate for each bucket. -/
namespace LogicUnity.Lanes.AstraC4.PrebucketedNumericPadKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3
open SingletonZeroNeighborNumericKernel GenericNumericPadKernel

abbrev PreparedBuckets := List (NatRows × NatRows)

def prebucketRows (p : NatRows × NatRows) : PreparedBuckets :=
  List.ofFn fun b : Fin 64 =>
    (p.1.filter (fun x=>x.1%64 == b.val),p.2.filter (fun x=>x.1%64 == b.val))

def prebucketFeatureChunk (features : PadPoint→List (ZeroNeighborKey×ℕ)) (d : List PadEdge) :
    PreparedBuckets :=
  prebucketRows (packedFeatureChunk features d)

def bucketRows (b : Fin 64) (g : PreparedBuckets) : NatRows × NatRows :=
  g.getD b.val ([],[])

def mergeFeatureBucket (b : Fin 64) (getSide : NatRows × NatRows→NatRows)
    (p : List PreparedBuckets) : NatRows :=
  packNat (p.flatMap fun row=>getSide (bucketRows b row))

private theorem bucketRows_prebucketRows (b : Fin 64) (p : NatRows × NatRows) :
    bucketRows b (prebucketRows p)=
      (p.1.filter (fun x=>x.1%64 == b.val),p.2.filter (fun x=>x.1%64 == b.val)) := by
  unfold bucketRows prebucketRows
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

private theorem atFlatMap {α : Type} (j : ℕ) (chunks : List α) (f : α→NatRows) :
    keyWeight j (chunks.flatMap f)=(chunks.map fun x=>keyWeight j (f x)).sum := by
  induction chunks with
  | nil=>rfl
  | cons a d ih=>simpa [keyWeight] using congrArg (keyWeight j (f a)+·) ih

private theorem weight_bucket_fst (j : ℕ) (chunks : List (NatRows × NatRows)) :
    keyWeight j (mergeFeatureBucket ⟨j%64,Nat.mod_lt _ (by decide)⟩ Prod.fst
      (chunks.map prebucketRows))=keyWeight j (chunks.flatMap Prod.fst) := by
  simp only [mergeFeatureBucket,weight_packNat,List.flatMap_map,atFlatMap,Function.comp_def,
    bucketRows_prebucketRows]
  simp only [SparsePadBalance.keyWeight_filter_of_true j (fun x=>x%64 == j%64) (by simp)]

private theorem weight_bucket_snd (j : ℕ) (chunks : List (NatRows × NatRows)) :
    keyWeight j (mergeFeatureBucket ⟨j%64,Nat.mod_lt _ (by decide)⟩ Prod.snd
      (chunks.map prebucketRows))=keyWeight j (chunks.flatMap Prod.snd) := by
  simp only [mergeFeatureBucket,weight_packNat,List.flatMap_map,atFlatMap,Function.comp_def,
    bucketRows_prebucketRows]
  simp only [SparsePadBalance.keyWeight_filter_of_true j (fun x=>x%64 == j%64) (by simp)]

theorem balanced_of_prebucketed_features (features : PadPoint→List (ZeroNeighborKey×ℕ))
    (chunks : List (List PadEdge)) (prepared : List PreparedBuckets)
    (eq : chunks.map (prebucketFeatureChunk features)=prepared)
    (checks : ∀ b, mergeFeatureBucket b Prod.fst prepared=mergeFeatureBucket b Prod.snd prepared)
    (j : ZeroNeighborKey) :
    featureTally features chunks.flatten PadEdge.src j =
      featureTally features chunks.flatten PadEdge.dst j := by
  have E : (chunks.map (packedFeatureChunk features)).map prebucketRows=prepared := by
    rw [List.map_map]
    exact eq
  rw [←E] at checks
  have H := congrArg (keyWeight (keyTag j)) (checks ⟨keyTag j%64,Nat.mod_lt _ (by decide)⟩)
  rw [weight_bucket_fst,weight_bucket_snd] at H
  exact (weight_packedFeatureChunk_src features chunks j).symm.trans
    (H.trans (weight_packedFeatureChunk_dst features chunks j))

end LogicUnity.Lanes.AstraC4.PrebucketedNumericPadKernel

#print axioms LogicUnity.Lanes.AstraC4.PrebucketedNumericPadKernel.balanced_of_prebucketed_features
