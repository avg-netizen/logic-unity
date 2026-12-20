import LogicUnity.CrossRepo.BOPathProductSelf

/-!
# Self-powers approach the next epsilon number

The diagonal function need not be continuous at an epsilon
number. The proof uses strict upper bounds at every finite
stage and continuity only of the base-ω power.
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


open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


noncomputable def diagonalHeight (a : O) (n : ℕ) := (fun x : O=>x^x)^[n] a

theorem diagonal_next (a : O) (n : ℕ) :
    diagonalHeight a (n+1)=diagonalHeight a n ^ diagonalHeight a n :=
  Function.iterate_succ_apply' _ _ _

theorem bigger (h : 1 < a) : a < a^a := by
  simpa only [opow_one] using (isNormal_opow h).strictMono h

theorem diagonal_ge (h : 1 < a) (n : ℕ) : a ≤ diagonalHeight a n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [diagonal_next]
    exact ih.trans (bigger (h.trans_le ih)).le

theorem diagonal_strict (h : 1 < a) : StrictMono (diagonalHeight a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [diagonal_next]
  exact bigger (h.trans_le (diagonal_ge h n))

theorem dyadic_subseq {f : ℕ → O} (v : Monotone f) :
    (⨆ m : ℕ, f (2^(m+1))) = ⨆ n,f n := by
  refine le_antisymm (Ordinal.iSup_le fun m=>Ordinal.le_iSup f (2^(m+1))) ?_
  refine Ordinal.iSup_le fun m=>(v ?_).trans (Ordinal.le_iSup (fun i : ℕ=>f (2^(i+1))) m)
  have := Nat.lt_two_pow_self (n:=m+1)
  omega

theorem diagonal_end (h : ω ≤ a) : (⨆ n,diagonalHeight a n)=endHeight a := by
  have p := one_lt_omega0.trans_le h
  have z : (ω:O)^endHeight a=endHeight a := by
    rw [end_spec h]
    exact nfp_fp (isNormal_opow one_lt_omega0) _
  apply le_antisymm
  · suffices t : ∀ n,diagonalHeight a n < endHeight a from Ordinal.iSup_le fun n=>(t n).le
    intro n
    induction n with
    | zero => exact over_base p
    | succ n ih =>
      rw [diagonal_next]
      exact ((isNormal_opow (p.trans_le (diagonal_ge p n))).strictMono ih).trans_le
        (at_epsilon z ih)
  rw [end_spec h]
  apply nfp_le_fp (isNormal_opow one_lt_omega0).monotone
  · exact Order.succ_le_iff.mpr ((diagonal_strict p (by decide : 0<1)).trans_le
      (Ordinal.le_iSup _ 1))
  rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  refine Ordinal.iSup_le fun n=>le_trans ?_ (Ordinal.le_iSup (diagonalHeight a) (n+1))
  rw [diagonal_next]
  exact opow_le_opow_left _ (h.trans (diagonal_ge p n))

theorem end_epsilon (b : O) : endHeight (ε_ b) = ε_ (b+1) := by
  rw [end_spec (omega0_lt_epsilon b).le,←Order.succ_eq_add_one,epsilon_succ_eq_nfp]


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.diagonal_next
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.bigger
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.diagonal_ge
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.diagonal_strict
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.dyadic_subseq
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.diagonal_end
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.end_epsilon
