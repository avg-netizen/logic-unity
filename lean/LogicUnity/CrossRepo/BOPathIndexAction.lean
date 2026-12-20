import LogicUnity.CrossRepo.BOPathIndexReplace

/-!
# Simultaneous induction over every starting index

The first link repeats the whole segment at successively higher
base indices. The induction hypothesis is therefore kept uniform
in both the prefix and its starting index.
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
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}

open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction

variable {T : ℕ → Pat} {F G : O → O}

open Order (IsNormal)


def Smaller (T : ℕ → Pat) (F : O → O) (P : Pat) :=
  ∀ ⦃W : Pat⦄ ⦃c : O⦄, Block W c → ∀ ⦃X⦄, StepR rawStep X P →
    Reaches X (stem++W) → Acts (placed T W) F c

theorem Smaller.prev (h : Smaller T F P) (u : Block U (F a)) (l : 0 < U.length) :
    Prev (slot U-3) (U++T (slot U)) (fun x=>F (a+x)) P := by
  intro W c k X z r
  rw [←place_at]
  exact h k z r u l

theorem Smaller.short (ih : Smaller T F P) (k : Block W x)
    (e : Reaches P (stem++W)) (ne : P≠stem++W) : Acts (placed T W) F x := by
  cases e with
  | refl => exact False.elim (ne rfl)
  | tail w r => exact ih k r w

theorem Advances.return_first (s : Advances T F)
    (k : Block (V++[nodeRow 3 (slot V)]) b)
    (ih : Smaller T F (stem++(V++[nodeRow 3 (slot V)]))) :
    Acts (placed T (V++[nodeRow 3 (slot V)])) F b := by
  obtain ⟨c,j,e⟩ := k.prefix
  have small := ih.short j e (by intro eq;have := congrArg List.length eq;simp at this)
  intro U a u l
  rw [hasRankRaw_unique k.rank j.first.rank,place_first s.toSegment l]
  exact (s.toSegment.placed V).close_rank small s.normal u l

theorem Advances.return_later (s : Advances T F)
    (k : Block (D++[nodeRow p i]) b) (lo : 4 ≤ p) (fit : p < slot D) (big : 4 ≤ i)
    (ih : Smaller T F (stem++(D++[nodeRow p i]))) :
    Acts (placed T (D++[nodeRow p i])) F b := by
  intro U a u l
  have hist := ih.prev u l
  have h := s.step u l
  obtain ⟨_,j,_⟩ := k.prefix
  obtain ⟨z,g⟩ := node_tags (pivot:=slot U-3) (U:=U++T (slot U)) (D:=D) (by omega : 3≤p) big
  obtain ⟨f,q,rfl,e,r⟩ := rank_lim z k.rank
  choose w step safe ranked using fun m=>hist.matched (m:=m) k.root (r m)
    (by simpa [rawStep,z] using e m) (e m)
    (later_calls h j.root.valid j.linked lo fit big (m+1))
  rw [place_at]
  apply assemble h k (limit_free g fun m=>⟨_,step m,safe m⟩)
  rw [Ordinal.add_iSup,s.normal.map_iSup bddAbove_of_small]
  exact .lim _ w g step ranked


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Smaller.prev
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Smaller.short
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Advances.return_first
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Advances.return_later
