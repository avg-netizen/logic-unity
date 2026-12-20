import LogicUnity.CrossRepo.BOPathProductCases

/-!
# Matching calls in a connected fragment

Upper rows take the M clause. Later pointers take the limit clause
with a common suffix for each positive copy index.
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


def Same (pivot : ℕ) (U : Pat) (F G : Option Pat) :=
  ∀ Q, F=some Q → ∃ W, Q=stem++W ∧ G=some (lay pivot U W) ∧ Linked W

theorem same_of_map {F G : Option Pat} {out : Option Pat}
    (x : F=out.map (stem++·)) (y : G=out.map (lay pivot U)) (z : ∀ W,out=some W → Linked W) :
    Same pivot U F G := by
  intro Q e
  rw [x] at e
  obtain ⟨W,h,rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨W,rfl,by rw [y,h];rfl,z W h⟩

theorem upper_calls (h : Block U a) (k : Block (D++[t]) b) (hi : Upper t) :
    Raw.case (stem++(D++[t]))=.M ∧ Raw.case (lay pivot U (D++[t]))=.M ∧
      Same pivot U (M (stem++(D++[t]))) (M (lay pivot U (D++[t]))) := by
  have nd := k.root.free.here
  have v := k.root.valid
  rw [←List.append_assoc] at nd v ⊢
  obtain ⟨s,g⟩ := active_tags (pivot:=pivot) h.root.valid v hi
  rw [s] at nd
  have ne : ¬ (body D t).isNone=true := by
    intro e
    rw [if_pos e] at nd
    contradiction
  rw [if_neg ne] at s g
  obtain ⟨out,l,r,f⟩ := active_moves_at_cut (pivot:=pivot) h.root.valid h.root.stable v (Linked.cat.mp k.linked).1 hi
  exact ⟨s,g,same_of_map l r f⟩

theorem expand_node (pos : 0 < p) :
    E (P++[nodeRow p i]) m=Eiter p m P := by
  rw [E,List.getLast?_concat,List.dropLast_concat,nodeRow,if_neg (by omega)]
  rfl

theorem later_calls (h : Block U a) (v : Valid (stem++D)) (s : Linked D) (lo : 4 ≤ p)
    (fit : p < (stem++D).length+1) (big : 4 ≤ i) (m : ℕ) :
    Same pivot U (E (stem++(D++[nodeRow p i])) m) (E (lay pivot U (D++[nodeRow p i])) m) := by
  rw [←List.append_assoc,lay_node _ _ (by omega) big,raised _ _ lo,
    expand_node (by omega),expand_node (by omega)]
  obtain ⟨out,l,r,f⟩ := iterate_at_cut (pivot:=pivot) h.root.valid v s lo fit m
  exact same_of_map l r f

theorem Block.prefix (h : Block (D++[t]) b) :
    ∃ c, Block D c ∧ Reaches (stem++(D++[t])) (stem++D) := by
  have e := RawStablePrefixAccess.complete_prefix_reached h.root.valid h.root.stable
    h.root.ranked (show 2 ≤ (stem++D).length by simp;omega)
    (by simp)
  rw [←List.append_assoc,List.take_left] at e
  rw [List.append_assoc] at e
  have f := h.root.reached e
  obtain ⟨c,j⟩ := f.ranked
  exact ⟨c,⟨(Linked.cat.mp h.linked).1,f,j⟩,e⟩


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.same_of_map
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.upper_calls
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.expand_node
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.later_calls
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.prefix

