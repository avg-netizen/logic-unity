import LogicUnity.CrossRepo.BOPathIndexStart

/-!
# Entering a derivative at its least fixed point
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


variable {z : O}

theorem EpsilonRange.prepend (e : EpsilonRange F) (w : (ω:O)^z=z) :
    EpsilonRange (Product.prepend z F) := by
  intro a
  obtain rfl|⟨i,rfl⟩ := zero_or_tail a
  · rwa [prepend_zero]
  rw [prepend_tail]
  exact e _

theorem epsilon_ge (w : (ω:O)^z=z) : ω ≤ z := by
  have p := (opow_pos _ omega0_pos).trans_eq w
  have m : 1≤z := by simpa [Order.succ_eq_add_one] using Order.succ_le_iff.mpr p
  have t := (isNormal_opow one_lt_omega0).monotone m
  rwa [opow_one,w] at t

theorem prepend_large (l : ω ≤ x) (z : O) (F : O → O) : prepend z F x=F x := by
  have e := prepend_tail z F x
  rwa [one_add_of_omega0_le l] at e

theorem first_walk (v : IsNormal F) (e : EpsilonRange F) :
    (⨆ n,walkIndex F 0 n) = deriv F 0 := by
  have d := deriv_fp v 0
  have p := e.derive v 0
  have small (n : ℕ) : walkIndex F 0 n < deriv F 0 := by
    induction n with
    | zero => exact (e.derive v).pos 0
    | succ n ih =>
      have t := (v.strictMono ih).trans_eq d
      rw [walk_next]
      have a := add_omega0_opow (ih.trans_eq p.symm)
      rw [p] at a
      exact ((isNormal_add_right _).strictMono t).trans_eq a
  refine le_antisymm (Ordinal.iSup_le fun i=>(small i).le) ?_
  rw [deriv_zero_right]
  apply nfp_le_fp v.monotone zero_le
  rw [v.map_iSup bddAbove_of_small]
  refine Ordinal.iSup_le fun i=>le_trans ?_ (Ordinal.le_iSup _ (i+1))
  rw [walk_next]
  exact le_add_self

theorem first_deriv (v : IsNormal F) (e : EpsilonRange F) (l : z<F 0) (w : (ω:O)^z=z) :
    deriv (prepend z F) 0=deriv F 0 := by
  have s := prepend_normal v l
  have d := deriv_fp v 0
  have f := deriv_fp s 0
  have a := epsilon_ge (e.derive v 0)
  have b := epsilon_ge ((e.prepend w).derive s 0)
  rw [prepend_large b] at f
  apply le_antisymm
  · rw [deriv_zero_right]
    apply nfp_le_fp s.monotone zero_le
    rw [prepend_large a,d]
  · rw [deriv_zero_right F]
    exact nfp_le_fp v.monotone zero_le f.le

theorem Advances.enter_deriv (s : Advances T F) (e : EpsilonRange F)
    (h : Block U (F 0)) (l : 0<U.length) : Block (U++Product.upgrade T (slot U)) (deriv F 0) := by
  have limit : (⨆ m : ℕ,F (walkIndex F 0 (2^(m+1))))=deriv F 0 := by
    rw [dyadic_subseq (f:=fun n=>F (walkIndex F 0 n))
      (s.normal.monotone.comp (e.strict _).monotone),←s.normal.map_iSup bddAbove_of_small,
      first_walk s.normal e,deriv_fp s.normal]
  rw [Product.upgrade,cap_eq,←limit]
  exact Block.close (s.feed_rank h l) (s.toSegment.feed.pos (slot_gt l))
    (fun m=>s.feeds h l (2^(m+1)))

theorem Launch.derivative (s : Launch T F z) (e : EpsilonRange F) (w : (ω:O)^z=z) :
    Launch (upgrade T) (deriv F) z := by
  refine ⟨s.toAdvances.upgrade e,s.below.trans_le
    ((s.normal.monotone zero_le).trans_eq (deriv_fp s.normal _)),?_⟩
  intro U h l
  rw [←first_deriv s.normal e s.below w]
  exact s.prepend_step.enter_deriv (e.prepend w) (by rwa [prepend_zero]) l


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.EpsilonRange.prepend
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.epsilon_ge
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.prepend_large
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.first_walk
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.first_deriv
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Advances.enter_deriv
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Launch.derivative
