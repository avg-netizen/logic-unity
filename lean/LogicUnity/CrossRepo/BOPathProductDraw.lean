import LogicUnity.CrossRepo.BOPathProductSplice

/-!
# Each row drawn during completion has room for a fresh cut
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


private theorem high_append {s t : Row} (hs : High s) (ht : High t) : High (s++t) :=
  fun x m=>(List.mem_append.mp m).elim (hs x) (ht x)

private theorem compBlock_linked {r : Row×ℕ} {S : Row} {i : ℕ}
    (r0 : Upper r) (hs : High S) (hi : 3  ≤  i) :
    Linked (compBlock r i S) := by
  obtain ⟨hr,len⟩ := r0
  have h (T : Row) (ht : High T) (k : ℕ) :
      High (completedCore r T++List.range' (i+1) k) := by
    apply high_append
    · unfold completedCore
      apply high_append
      · apply high_append
        · exact fun x m=>hr _ (List.mem_of_mem_take m)
        · exact ht
      · exact fun x m=>hr _ (List.mem_of_mem_drop (List.mem_of_mem_dropLast m))
    · intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_range'.mp hx
      omega
  intro t m
  unfold compBlock at m
  rcases List.mem_append.mp m with drawn|last
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp drawn
    have lt := List.mem_range.mp hj
    refine .upper ⟨h _ (fun x m=>hs _ (List.mem_of_mem_take m)) _,?_⟩
    simp only [completedCore,List.length_append,List.length_take,List.length_dropLast,
      List.length_drop,List.length_range']
    omega
  · obtain rfl := List.mem_singleton.mp last
    refine .upper ⟨h S hs _,?_⟩
    simp only [completedCore,List.length_append,List.length_take,List.length_dropLast,
      List.length_drop,List.length_range']
    omega

theorem suffix_linked {S : Row} (iso : Linked D) (hi : Upper r) (hs : High S) :
    Linked (suffixSplice D k r S) := by
  unfold suffixSplice
  rw [Linked.cat,Linked.cat]
  refine ⟨⟨fun _ h=>iso _ (List.mem_of_mem_take h),compBlock_linked hi hs (by omega)⟩,?_⟩
  intro t m
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
  exact (iso q (List.mem_of_mem_drop mq)).map (f:=bump (k+4) S.length)
    (by intro x hx;unfold bump;split <;>omega)
    (by simp [bump])


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.suffix_linked
