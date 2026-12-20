import LogicUnity.CrossRepo.BOPathIndexHigher

/-!
# Iterating the derivative pair at a fixed earlier address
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


theorem pair_first (j : ℕ) (U V : Pat) :
    U++placed (pairAt j) (V++[nodeRow 3 (slot V)]) (slot U)=
      closeAt U (placed (pairAt j) V (slot U)) := by
  have e : jump (slot U-3) (U++pairAt j (slot U)).length 3=slot U := by
    rw [jump,if_pos rfl,List.length_append,slot_eq]
    simp only [pairAt,List.length_cons,List.length_nil]
    omega
  rw [place_at,closeAt,place_at]
  unfold slot
  rw [layer_node (by simp) le_rfl]
  exact congrArg (fun x=>_++[nodeRow x _]) e

theorem higher_open (T : ℕ → Pat) (U V : Pat) :
    U++higher V T (slot U)=U++T (slot U) ++
      placed (pairAt (slot U)) V (slot (U++T (slot U))) := by
  rw [higher,slot_add,List.append_assoc]

theorem higher_first (T : ℕ → Pat) (U V : Pat) :
    U++higher (V++[nodeRow 3 (slot V)]) T (slot U)=
      closeAt (U++T (slot U)) (placed (pairAt (slot U)) V (slot (U++T (slot U)))) := by
  rw [higher_open,pair_first]

theorem pair_iter (s : Segment T) (l : 0<U.length) (V : Pat) (n : ℕ) :
    sequence (U++T (slot U)) (placed (pairAt (slot U)) V (slot (U++T (slot U)))) n=
    U++((higher V)^[n] T) (slot U) := by
  have g := slot_gt l
  have p : slot U < slot (U++T (slot U)) := by
    rw [slot_add]
    exact Nat.lt_add_of_pos_right (s.pos g)
  induction n with
  | zero => rw [sequence_zero];rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',higher_open,←ih,sequence_step,sequence_slot,
      placed_pair_shift g p V (g.trans p) le_rfl,sh,if_pos p]


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.pair_first
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.higher_open
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.higher_first
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.pair_iter
