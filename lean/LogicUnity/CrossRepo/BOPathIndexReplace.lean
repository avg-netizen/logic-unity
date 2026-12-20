import LogicUnity.CrossRepo.BOPathIndexRules

/-!
# Replacing the first owner by an index step

The new first owner of the suffix is j. The step has positive length
w. Later addresses shift by j−4+w.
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


def placed (T : ℕ → Pat) (V : Pat) (j : ℕ) : Pat :=
  T j ++ relabel (j-3) (j-4+(T j).length) V

theorem place_at (T : ℕ → Pat) (U V : Pat) :
    U++placed T V (slot U) = layer (slot U-3) (U++T (slot U)) V := by
  simp [placed,layer,slot_eq]

theorem shift_jump {j c w : ℕ} (g : 4 < j) (e : 4 < c) (h : c ≤ j) (l : 0 < w)
    (d i : ℕ) :
    sh c d (jump (j-3) (j-4+w) i)=jump (j+d-3) (j+d-4+w) i := by
  unfold jump sh
  split_ifs <;>omega

theorem shift_placed (s : Segment T) (V : Pat)
    (g : 4 < j) (e : 4 < c) (h : c ≤ j) (d : ℕ) :
    liftAt c d (placed T V j)=placed T V (j+d) := by
  have eq := s.shift j g c e h d
  have sz : (T (j+d)).length=(T j).length := by rw [←eq,lift_len]
  simp only [placed,lift_append,eq,sz]
  congr 1
  simp only [liftAt,relabel,List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,mapRow,List.map_map]
  congr 1
  apply List.map_congr_left
  exact fun x _=>shift_jump g e h (s.pos g) _ _

theorem Segment.placed (s : Segment T) (V : Pat) : Segment (Product.placed T V) := by
  refine ⟨?_,fun _ h _ e l d=>shift_placed s V h e l d⟩
  intro j h
  obtain ⟨P,w⟩ := s.head j h
  unfold Product.placed
  rw [w]
  exact ⟨_,rfl⟩

theorem place_low (s : Segment T) (l : 0<U.length) :
    jump (slot U-3) (U++T (slot U)).length 3=slot U := by
  have h := s.pos (slot_gt l)
  rw [jump,if_pos rfl,List.length_append]
  rw [slot_eq] at h ⊢
  omega

theorem place_first (s : Segment T) (l : 0<U.length) :
    U++placed T (V++[nodeRow 3 (slot V)]) (slot U)=closeAt U (placed T V (slot U)) := by
  rw [place_at,closeAt,place_at]
  unfold slot
  rw [layer_node (by simp) le_rfl]
  exact congrArg (fun x=>_++[nodeRow x _]) (place_low s l)


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.place_at
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.shift_jump
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.shift_placed
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Segment.placed
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.place_low
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.place_first
