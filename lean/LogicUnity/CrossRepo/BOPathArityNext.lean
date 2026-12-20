import LogicUnity.CrossRepo.BOPathIndexNewLine
import LogicUnity.CrossRepo.FiniteArityVeblen

/-!
# Advancing to the least point above an arbitrary starting rank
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


noncomputable def nextOf (F : O → O) (z : O) := sInf {x | z<x ∧ x ∈ Set.range F}

theorem next_spec (v : IsNormal F) (z : O) :
    IsLeast {x | z<x ∧ x ∈ Set.range F} (nextOf F z) := by
  have p : {x | z<x ∧ x ∈ Set.range F}.Nonempty :=
    ⟨F (z+1),(lt_add_one z).trans_le v.strictMono.le_apply,_,rfl⟩
  exact ⟨csInf_mem p,fun _ h=>csInf_le' h⟩

theorem next_at (v : IsNormal F) (a : O) : nextOf F (F a)=F (a+1) := by
  have h := next_spec v (F a)
  refine le_antisymm (h.2 ⟨v.strictMono (lt_add_one a),_,rfl⟩) ?_
  obtain ⟨b,w⟩ := h.1.2
  exact (v.monotone (Order.succ_le_iff.mpr (v.strictMono.lt_iff_lt.mp
    (h.1.1.trans_eq w.symm)))).trans_eq w

theorem next_first (v : IsNormal F) (p : z<F 0) : nextOf F z=F 0 := by
  have h := next_spec v z
  obtain ⟨x,w⟩ := h.1.2
  exact le_antisymm (h.2 ⟨p,_,rfl⟩) ((v.monotone zero_le).trans_eq w)

theorem next_tail (v : IsNormal F) (u : IsNormal G) (h : Tail F G z) :
    nextOf F z=G 0 := by
  have p := next_spec v z
  obtain ⟨x,w⟩ := (h _).mpr p.1
  exact le_antisymm (p.2 ((h _).mp ⟨_,rfl⟩)) ((u.monotone zero_le).trans_eq w)

def Takes (T : ℕ → Pat) (F : O → O) :=
  ∀ ⦃U z⦄, Block U z → (ω:O)^z=z → 0<U.length → Block (U++T (slot U)) (nextOf F z)

structure Jumps (T : ℕ → Pat) (F : O → O) : Prop extends Segment T where
  normal : IsNormal F
  eps : EpsilonRange F
  step : Takes T F

theorem Jumps.advances (s : Jumps T F) : Advances T F := by
  refine ⟨s.toSegment,s.normal,?_⟩
  intro U a h l
  rw [←next_at s.normal]
  exact s.step h (s.eps _) l


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.next_spec
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.next_at
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.next_first
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.next_tail
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Jumps.advances
