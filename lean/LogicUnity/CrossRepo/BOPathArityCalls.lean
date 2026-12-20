import LogicUnity.CrossRepo.BOPathArityIterate

/-!
# Transporting the first point above the cut through each literal child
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


theorem Prior.prev (ih : Prior rnk P) (s : Jumps T F) (h : Block U z) (e : (ω:O)^z=z)
    (l : 0<U.length) :
    Prev (slot (U++T (slot U))-3) (U++grow rnk T (slot U)) (past rnk F z) P := by
  intro W c k X t r
  rw [←embedAt_at]
  exact (ih k t r s).step h e l

theorem Prior.up (ih : Prior rnk (stem++(D++[t]))) (bld : Rung rnk)
    (k : Block (D++[t]) b) (hi : Upper t) : Coordinate rnk (D++[t]) b := by
  intro T F s
  refine ⟨s.toSegment.embedAt _ _,sec_normal s.normal s.eps _ _,s.eps.sec s.normal _ _,?_⟩
  intro U z h e l
  rw [embedAt_at]
  exact transfer_m (φ:=past rnk F z) ((bld s).step h e l) k hi (ih.prev s h e l)

theorem Prior.later (ih : Prior rnk (stem++(D++[nodeRow p i]))) (bld : Rung rnk)
    (k : Block (D++[nodeRow p i]) b) (lo : 4 ≤ p) (fit : p < slot D) (big : 4 ≤ i) :
    Coordinate rnk (D++[nodeRow p i]) b := by
  intro T F s
  refine ⟨s.toSegment.embedAt _ _,sec_normal s.normal s.eps _ _,s.eps.sec s.normal _ _,?_⟩
  intro U a u e l
  have h := (bld s).step u e l
  have hist := ih.prev s u e l
  obtain ⟨_,j,_⟩ := k.prefix
  obtain ⟨z,g⟩ := node_tags (pivot:=slot (U++T (slot U))-3)
    (U:=U++grow rnk T (slot U)) (D:=D) (by omega : 3≤p) big
  obtain ⟨f,q,w,d,r⟩ := rank_lim z k.rank
  have strict (m : ℕ) : f m < b :=
    (lt_add_of_pos_right _ omega0_pos).trans_le
      (limit_gap k.root.valid k.root.stable k.root.free k.rank (r m) z (d m))
  choose v step safe ranked using fun m=>hist.matched (m:=m) k.root (r m)
    (by simpa [rawStep,z] using d m) (d m)
    (later_calls h j.root.valid j.linked lo fit big (m+1))
  change Block _ (past rnk F a b)
  rw [embedAt_at,past_limit s.normal s.eps _ strict w]
  exact assemble h k (limit_free g fun m=>⟨_,step m,safe m⟩) (.lim _ v g step ranked)

theorem Prior.build (ih : Prior rnk (stem++V)) (bld : Rung rnk) (k : Block V b) :
    Coordinate rnk V b := by
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · intro T F s
    rw [hasRankRaw_unique k.rank unit.rank,embed_empty]
    exact bld s
  have v := k.root.valid
  rw [←List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with z|⟨p,lo,fit,rfl⟩
  · exact ih.up bld k z
  rcases lo.eq_or_lt with w|l
  · subst p
    obtain ⟨c,j,e⟩ := k.prefix
    have small := ih.short j e (by intro eq;have := congrArg List.length eq;simp at this)
    rw [hasRankRaw_unique k.rank j.first.rank]
    exact small.first j
  exact ih.later bld k l fit (by simp)

private theorem coordinate_accessible (bld : Rung rnk) (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → Reaches P (stem++V) → Coordinate rnk V b := by
  induction w with
  | intro P _ ih =>
    intro V b k r
    cases r with
    | refl =>
      refine Prior.build ?_ bld k
      intro W c q X e z
      exact ih X e q z
    | tail w e => exact ih _ e k w

theorem Rung.coordinate (bld : Rung rnk) (k : Block V b) : Coordinate rnk V b :=
  coordinate_accessible bld (raw_calls_accessible k.rank) k (.refl _)


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Prior.prev
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Prior.up
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Prior.later
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Prior.build
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Rung.coordinate
