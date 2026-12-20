import LogicUnity.CrossRepo.BOPathArityOmega

/-!
# Repeating the two literal rows that increase arity

A copy fixes both earlier pointers. Only the positions of the reader
and its closing node move. This keeps the original index available in
every copy.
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

open FiniteArityVeblen (Sec sec_zero sec_props range_sec)
open LogicUnity.Lanes.AstraA6 (higherDerivative higherDerivative_step rangeHierarchy
  rangeHierarchy_zero rangeHierarchy_succ rangeHierarchy_limit rangeHierarchy_stages
  rangeHierarchy_diag_normal finiteVeblen_eq_rangeHierarchy)
variable {z : O} {rnk : ℕ}

def arityPair (j k a : ℕ) : Pat := [readAt j k a,nodeRow j (a+1)]

theorem arityPair_shift (g : 4<j) (p : j<k) (t : k<c) (d : ℕ) :
    liftAt c d (arityPair j k c)=arityPair j k (c+d) := by
  change liftAt c d ([readAt j k c]++[nodeRow j (c+1)]) =
    [readAt j k (c+d)]++[nodeRow j (c+d+1)]
  rw [lift_append,lift_row (by omega) (by omega) (by omega),
    show c+1+d=c+d+1 by omega]
  have w : sh c d j=j := if_pos (by omega)
  rw [w]
  congr 1
  simp [liftAt,mapRow,readAt,sh,show 3<c by omega,show 4<c by omega,
    show j<c by omega,t,show ¬c+1<c by omega]
  omega

def arityRows (T : ℕ → Pat) (j : ℕ) : Pat :=
  arityPair j (j+(T j).length) (j+(T j).length+2)

theorem grow_one (T : ℕ → Pat) (j : ℕ) :
    grow 1 T j = grow 0 T j ++ arityRows T j := by
  rw [grow,grow,List.append_assoc]
  rfl

theorem arity_copies (s : Segment T) (l : 0<U.length) (n : ℕ) :
    sequence (U++grow 0 T (slot U)) (arityRows T (slot U)) n =
      U++grow n T (slot U) := by
  induction n with
  | zero => rw [sequence_zero]
  | succ n ih =>
    have g := slot_gt l
    have p : slot U<slot U+(T (slot U)).length := Nat.lt_add_of_pos_right (s.pos g)
    rw [sequence_step,ih,slot_add,grow_len,←Nat.add_assoc]
    change _ ++ liftAt (slot U+(T (slot U)).length+2) (2*n)
      (arityPair (slot U) (slot U+(T (slot U)).length) (slot U+(T (slot U)).length+2)) = _
    rw [arityPair_shift g p (by omega),grow,grow,frame,←List.append_assoc,←List.append_assoc,←List.append_assoc]
    rw [show slot U+(T (slot U)).length+2+2*n =
      slot U+(T (slot U)).length+width n by unfold width;omega]
    rfl

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.arityPair_shift
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.grow_one
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.arity_copies
