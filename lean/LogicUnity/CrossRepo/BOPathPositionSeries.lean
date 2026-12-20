import LogicUnity.CrossRepo.BOPathPositionExtend

/-!
# Concatenating increments with both earlier labels fixed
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

open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef diag_normal mem_range_sec sec_fix
  base_fix_of_sec range_sec_mono range_sec_base diag_eq_self_iff)
open TransfiniteVeblenCodeFinite (fin_sec_eq fixAll_succ_iff)
variable {π ρ σ : O} {A B : ℕ → ℕ → Pat}

theorem extend_open (A : ℕ → ℕ → Pat) (T : ℕ → Pat) (U V : Pat) :
    U++attach (extendBy V A) T (slot U) = U++attach A T (slot U) ++
      placed (arityPair (slot U) (slot (U++T (slot U)))) V (slot (U++attach A T (slot U))) := by
  simp [attach,extendBy,slot_add,Nat.add_assoc]

theorem extend_layer (A : ℕ → ℕ → Pat) (T : ℕ → Pat) (U V : Pat) :
    U++attach (extendBy V A) T (slot U) =
      layer (slot (U++attach A T (slot U))-3) (U++attach (extendBy [] A) T (slot U)) V := by
  rw [extend_open,extend_open,place_at]
  simp only [placed,List.map_nil,relabel,List.append_nil]

theorem extend_shift (g : 4<j) (p : j<k) (l : k<c) (d : ℕ) (V : Pat) :
    liftAt c d (placed (arityPair j k) V c)=placed (arityPair j k) V (c+d) :=
  write_shift (by omega) (by omega) le_rfl (arityPair_shift g p l d) (show 0<2 by decide) V

theorem extend_iter (t : Frames A) (s : Segment T) (l : 0<U.length) (V : Pat) (n : ℕ) :
    sequence (U++attach A T (slot U))
      (placed (arityPair (slot U) (slot (U++T (slot U)))) V (slot (U++attach A T (slot U)))) n =
      U++attach ((extendBy V)^[n] A) T (slot U) := by
  have g := slot_gt l
  have p : slot U < slot (U++T (slot U)) := by
    rw [slot_add]
    exact Nat.lt_add_of_pos_right (s.pos g)
  have y : slot (U++T (slot U)) < slot (U++attach A T (slot U)) := by
    rw [slot_add,slot_add,attach,List.length_append,←Nat.add_assoc]
    exact Nat.lt_add_of_pos_right (t.pos _ _)
  induction n with
  | zero => rw [sequence_zero];rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',extend_open,←ih,sequence_step,sequence_slot,extend_shift g p y]

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.extend_open
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.extend_layer
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.extend_shift
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.extend_iter
