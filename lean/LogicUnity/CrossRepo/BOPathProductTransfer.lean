import LogicUnity.CrossRepo.BOPathProductInduction

/-!
# Rank transfer at M steps and limits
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
variable {pivot : ℕ}
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


variable {φ : O → O}

theorem transfer_m (h : Block U a) (k : Block (D++[t]) b) (hi : Upper t)
    (ih : Prev pivot U φ (stem++(D++[t]))) : Block (layer pivot U (D++[t])) (φ b) := by
  obtain ⟨z,g,r⟩ := upper_calls (pivot:=pivot) h k hi
  obtain ⟨Q,j,q⟩ := rank_m z k.rank
  obtain ⟨R,e,f,p⟩ := ih.matched (m:=0) k.root q (by simpa [rawStep,z] using j) j r
  refine assemble h k ?_ (.trans g e p)
  apply start (by rw [g];decide)
  intro i X x
  by_cases d : i=0
  · have w : R=X := by simpa [rawStep,g,d,e] using x
    exact w ▸ f
  · simp [rawStep,g,d] at x

theorem transfer_lim (law : Law pivot U a φ) (h : Block U a) (k : Block V b)
    (z : Raw.case (stem++V)=.limit) (g : Raw.case (lay pivot U V)=.limit)
    (s : ∀ m, Same pivot U (E (stem++V) (m+1)) (E (lay pivot U V) (m+1)))
    (ih : Prev pivot U φ (stem++V)) : Block (layer pivot U V) (φ b) := by
  obtain ⟨f,q,rfl,e,r⟩ := rank_lim z k.rank
  choose w step safe ranked using fun m=>ih.matched (m:=m) k.root (r m)
    (by simpa [rawStep,z] using e m) (e m) (s m)
  apply assemble h k (limit_free g fun m=>⟨_,step m,safe m⟩)
  rw [law.continuous]
  exact .lim _ w g step ranked

theorem transfer_later (law : Law pivot U a φ) (h : Block U a) (k : Block (D++[nodeRow p i]) b)
    (lo : 4 ≤ p) (fit : p < (stem++D).length+1) (big : 4 ≤ i)
    (ih : Prev pivot U φ (stem++(D++[nodeRow p i]))) :
    Block (layer pivot U (D++[nodeRow p i])) (φ b) := by
  obtain ⟨_,j,_⟩ := k.prefix
  obtain ⟨z,g⟩ := node_tags (pivot:=pivot) (U:=U) (D:=D) (by omega : 3≤p) big
  exact transfer_lim law h k z g (fun m=>later_calls h j.root.valid j.linked lo fit big (m+1)) ih


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.transfer_m
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.transfer_lim
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.transfer_later

