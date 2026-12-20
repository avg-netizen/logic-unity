import LogicUnity.CrossRepo.BOPathArityMove

/-!
# Any linked block may occupy the leading coordinate of any finite section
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


theorem Rung.copies (u : Rung rnk) (s : Jumps T F) (h : Block U z)
    (e : (ω:O)^z=z) (l : 0<U.length) (n : ℕ) :
    Block (sequence U (stepAt rnk T (slot U)) n) ((climbSec rnk F)^[n] z) := by
  induction n with
  | zero => rw [sequence_zero]; exact h
  | succ n ih =>
    have t : (ω:O)^((climbSec rnk F)^[n] z)=(climbSec rnk F)^[n] z := by
      cases n with
      | zero => exact e
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact climb_eps s.normal s.eps _ _
    rw [(s.toSegment.stepAt rnk).repeat_step l,Function.iterate_succ_apply']
    exact u.moving s ih t (by simp only [sequence,List.length_append];omega)

theorem Rung.next (u : Rung rnk) : Rung (rnk+1) := by
  intro T F s
  refine ⟨s.toSegment.grow _,sec_normal s.normal s.eps _ _,s.eps.sec s.normal _ _,?_⟩
  intro U z h e l
  change Block _ (past (rnk+1) F z 1)
  rw [grow_next,cap_eq,←climb_sup s.normal s.eps]
  exact Block.close (u.moving s h e l) ((s.toSegment.stepAt rnk).pos (slot_gt l))
    (fun m=>u.copies s h e l _)

theorem all_rungs (r : ℕ) : Rung r := by
  induction r with
  | zero =>
    intro T F s
    rw [grow_zero,FiniteArityVeblen.sec_zero_len,veblenWith_one s.normal]
    exact s.derivative
  | succ r ih => exact ih.next

theorem Jumps.coordinate (s : Jumps T F) (r : ℕ) (k : Block V b) :
    Jumps (embedAt r V T) (Sec r F b) :=
  (all_rungs r).coordinate k s

theorem linked_coordinate (r : ℕ) (k : Block V b) :
    Jumps (embedAt r V epsStep) (Sec r (fun x=>ε_ x) b) :=
  epsilon_jump.coordinate r k

theorem section_rank (r : ℕ) (h : Block U z) (e : (ω:O)^z=z) (l : 0<U.length)
    (k : Block V b) :
    Block (U++embedAt r V epsStep (slot U)) (past r (fun x=>ε_ x) z b) :=
  (linked_coordinate r k).step h e l


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Rung.copies
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Rung.next
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.all_rungs
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Jumps.coordinate
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.linked_coordinate
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.section_rank
