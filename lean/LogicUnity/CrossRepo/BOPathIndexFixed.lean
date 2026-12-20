import LogicUnity.CrossRepo.BOPathIndexFeedback

/-!
# Iterating x ↦ x + F(x) between two fixed points

When the values of F are epsilon numbers, addition cannot reach
the next fixed point in finitely many steps. The supremum is a
fixed point by normality and the two inequalities at each step.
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


def EpsilonRange (F : O → O) := ∀ x, (ω:O)^F x=F x

noncomputable def walkIndex (F : O → O) (x : O) (n : ℕ) :=
  (fun y=>y+F y)^[n] x

theorem walk_next (F : O → O) (x : O) (n : ℕ) :
    walkIndex F x (n+1)=walkIndex F x n + F (walkIndex F x n) :=
  Function.iterate_succ_apply' _ _ _

theorem EpsilonRange.derive (v : IsNormal F) (e : EpsilonRange F) :
    EpsilonRange (deriv F) := by
  intro x
  rw [←deriv_fp v x]
  exact e _

theorem EpsilonRange.pos (h : EpsilonRange F) (x : O) : 0 < F x := by
  exact (opow_pos _ omega0_pos).trans_eq (h x)

theorem EpsilonRange.strict (h : EpsilonRange F) (x : O) : StrictMono (walkIndex F x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [walk_next]
  exact lt_add_of_pos_right _ (h.pos _)

theorem EpsilonRange.fix (v : IsNormal F) (h : EpsilonRange F) (x : O) :
    (⨆ n,walkIndex F (deriv F x) n) = deriv F (x+1) := by
  have d := deriv_fp v (x+1)
  have p := h.derive v (x+1)
  have small (n : ℕ) : walkIndex F (deriv F x) n < deriv F (x+1) := by
    induction n with
    | zero => exact (isNormal_deriv F).strictMono (lt_add_one x)
    | succ n ih =>
      have t := (v.strictMono ih).trans_eq d
      rw [walk_next]
      have e := add_omega0_opow (ih.trans_eq p.symm)
      rw [p] at e
      exact ((isNormal_add_right _).strictMono t).trans_eq e
  refine le_antisymm (Ordinal.iSup_le fun i=>(small i).le) ?_
  rw [deriv_add_one]
  apply nfp_le_fp v.monotone
  · rw [←Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (((h.strict (deriv F x)) (by decide : 0 < 1)).trans_le
      (Ordinal.le_iSup _ 1))
  rw [v.map_iSup bddAbove_of_small]
  refine Ordinal.iSup_le fun i=>le_trans ?_ (Ordinal.le_iSup _ (i+1))
  rw [walk_next]
  exact le_add_self


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.walk_next
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.EpsilonRange.derive
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.EpsilonRange.pos
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.EpsilonRange.strict
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.EpsilonRange.fix
