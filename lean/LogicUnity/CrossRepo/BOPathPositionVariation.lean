import LogicUnity.CrossRepo.BOPathPositionContinuous

/-!
# Continuity in the ordinal position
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

noncomputable def firstLevel (F : O → O) (π : O) := level π F 1

theorem prior_fixed (v : IsNormal F) (e : EpsilonRange F) (p : π<ρ)
    (w : x ∈ Set.range (firstLevel F ρ)) (l : b<x) : level π F b x=x := by
  have d := ((first_mem v (e.pos 0)).mp w).2 π p
  unfold Diag at d
  change level π F x 0=x at d
  simpa only [d] using level_smaller v e π l 0

theorem by_position (v : IsNormal F) (e : EpsilonRange F) :
    Decreasing (firstLevel F) := by
  refine ⟨fun _=>level_normal v e _ _,?_,?_⟩
  · intro a b l x
    exact prior_fixed v e l ⟨_,rfl⟩ (one_lt_omega0.trans_le (epsilon_ge (e.atLevel v b 1 x)))
  intro b x l h
  have p (a : O) (t : a<b) := (first_mem v (e.pos 0) (x:=x) (π:=a)).mp ⟨x,h a t⟩
  exact (first_mem v (e.pos 0)).mpr
    ⟨(p 0 l.bot_lt).1,fun a t=>(p _ (l.add_one_lt t)).2 a (lt_add_one _)⟩

noncomputable def shifted (π : O) (F : O → O) (z b : O) :=
  afterAt (firstLevel F) z (π+b)

theorem shifted_sup (v : IsNormal F) (e : EpsilonRange F) (π : O)
    {f : ℕ → O} (l : ∀ i, f i<b) (w : b=⨆ i,f i) (z : O) :
    shifted π F z b=⨆ i,shifted π F z (f i) := by
  have n := isNormal_add_right π
  have u : π+b=⨆ i,π+f i := by rw [w];exact n.map_iSup bddAbove_of_small
  exact (by_position v e).sup (fun i=>n.strictMono (l i)) u z

theorem first_succ (v : IsNormal F) (e : EpsilonRange F) (π : O) :
    firstLevel F (π+1)=deriv (Diag π F) := by
  refine by_range (level_normal v e _ _) (isNormal_deriv _) ?_
  ext x
  rw [firstLevel,first_mem v (e.pos 0),fixAll_succ_iff _ v (e.pos 0),
    mem_range_deriv (diag_normal π v (e.pos 0))]

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.prior_fixed
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.by_position
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.shifted_sup
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.first_succ
