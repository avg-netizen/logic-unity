import LogicUnity.CrossRepo.BOPathIndexTower
import LogicUnity.CrossRepo.BOPathGap

/-!
# Matched calls in the higher-level construction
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


theorem Advances.prepared (s : Advances T F) (e : EpsilonRange F) (p : 0 < b)
    (h : Block U (veblenWith F b x)) (l : 0<U.length) :
    ∃ a, Block (U++Product.upgrade T (slot U)) a := by
  have r : F (veblenWith F b x)=veblenWith F b x := by
    simpa using level_above (x:=x) s.normal p
  obtain ⟨a,w⟩ := (mem_range_deriv s.normal).mpr r
  rw [←w] at h
  exact ⟨_,(s.upgrade e).step h l⟩

theorem Lesser.matched {A B : Option Pat} (ih : Lesser P) (s : Advances T F)
    (e : EpsilonRange F) (h : Block U (veblenWith F b x)) (l : 0<U.length)
    (v : Root P) (r : HasRankRaw Q b) (u : rawStep P m=some Q) (p : A=some Q)
    (z : Same (slot (U++T (slot U))-3) (U++Product.upgrade T (slot U)) A B) :
    ∃ R, B=some R ∧ NoDel R ∧ HasRankRaw R (veblenWith F b (x+1)) := by
  obtain ⟨W,rfl,j,w⟩ := z Q p
  have f := (ih ⟨w,v.child u,r⟩ ⟨m,u⟩ (.refl _) s e).step h l
  rw [higher_at] at f
  refine ⟨_,j,?_⟩
  rw [←as_layer]
  exact ⟨f.root.free,f.rank⟩

theorem Lesser.up (ih : Lesser (stem++(D++[t]))) (k : Block (D++[t]) b)
    (hi : Upper t) : Lifts (D++[t]) b := by
  intro T F s e
  refine ⟨s.toSegment.higher _,isNormal_veblenWith s.normal _,?_⟩
  intro U x u l
  obtain ⟨_,h⟩ := s.prepared e k.positive u l
  obtain ⟨z,g,r⟩ := upper_calls (pivot:=slot (U++T (slot U))-3) h k hi
  obtain ⟨Q,j,q⟩ := rank_m z k.rank
  obtain ⟨R,w,f,y⟩ := ih.matched (m:=0) s e u l k.root q (by simpa [rawStep,z] using j) j r
  rw [higher_at]
  refine assemble h k ?_ (.trans g w y)
  apply start (by rw [g];decide)
  intro i X a
  by_cases d : i=0
  · have t' : R=X := by simpa [rawStep,g,d,w] using a
    exact t' ▸ f
  · simp [rawStep,g,d] at a

theorem Lesser.later (ih : Lesser (stem++(D++[nodeRow p i]))) (k : Block (D++[nodeRow p i]) b)
    (lo : 4 ≤ p) (fit : p < slot D) (big : 4 ≤ i) :
    Lifts (D++[nodeRow p i]) b := by
  intro T F s e
  refine ⟨s.toSegment.higher _,isNormal_veblenWith s.normal _,?_⟩
  intro U x u l
  obtain ⟨_,h⟩ := s.prepared e k.positive u l
  obtain ⟨_,j,_⟩ := k.prefix
  obtain ⟨z,g⟩ := node_tags (pivot:=slot (U++T (slot U))-3)
    (U:=U++Product.upgrade T (slot U)) (D:=D) (by omega : 3≤p) big
  obtain ⟨f,q,w,d,r⟩ := rank_lim z k.rank
  have strict (m : ℕ) : f m < b :=
    (lt_add_of_pos_right _ omega0_pos).trans_le
      (limit_gap k.root.valid k.root.stable k.root.free k.rank (r m) z (d m))
  have low (m : ℕ) : Block U (veblenWith F (f m) (veblenWith F b x)) := by
    rw [level_above s.normal (strict m)]
    exact u
  choose v step safe ranked using fun m=>ih.matched (m:=m) s e (low m) l k.root (r m)
    (by simpa [rawStep,z] using d m) (d m)
    (later_calls h j.root.valid j.linked lo fit big (m+1))
  rw [higher_at,←index_sup s.normal strict w x]
  exact assemble h k (limit_free g fun m=>⟨_,step m,safe m⟩) (.lim _ v g step ranked)


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Advances.prepared
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Lesser.matched
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Lesser.up
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Lesser.later
