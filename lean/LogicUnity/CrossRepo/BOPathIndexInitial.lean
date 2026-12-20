import LogicUnity.CrossRepo.BOPathIndexEnter

/-!
# All linked blocks preserve the entry at the least point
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

theorem Earlier.prev (ih : Earlier P) (s : Launch T F z) (e : EpsilonRange F)
    (w : (ω:O)^z=z) (u : Block U z) (l : 0<U.length) :
    Prev (slot (U++T (slot U))-3) (U++upgrade T (slot U)) (veblenWith F · 0) P := by
  intro W c k X t r
  rw [←higher_at]
  exact (ih k t r s e w).enter u l

theorem Earlier.up (ih : Earlier (stem++(D++[t]))) (k : Block (D++[t]) b)
    (hi : Upper t) : Enters (D++[t]) b := by
  intro T F z s e w
  refine ⟨k.lifts s.toAdvances e,s.lt_level _,?_⟩
  intro U u l
  rw [higher_at]
  exact transfer_m (φ:=fun x=>veblenWith F x 0) ((s.derivative e w).enter u l) k hi (ih.prev s e w u l)

theorem Earlier.later (ih : Earlier (stem++(D++[nodeRow p i]))) (k : Block (D++[nodeRow p i]) b)
    (lo : 4 ≤ p) (fit : p < slot D) (big : 4 ≤ i) :
    Enters (D++[nodeRow p i]) b := by
  intro T F a s e w
  refine ⟨k.lifts s.toAdvances e,s.lt_level _,?_⟩
  intro U u l
  have h := (s.derivative e w).enter u l
  have hist := ih.prev s e w u l
  obtain ⟨_,j,_⟩ := k.prefix
  obtain ⟨z,g⟩ := node_tags (pivot:=slot (U++T (slot U))-3)
    (U:=U++upgrade T (slot U)) (D:=D) (by omega : 3≤p) big
  obtain ⟨f,q,rfl,d,r⟩ := rank_lim z k.rank
  choose v step safe ranked using fun m=>hist.matched (m:=m) k.root (r m)
    (by simpa [rawStep,z] using d m) (d m)
    (later_calls h j.root.valid j.linked lo fit big (m+1))
  rw [higher_at,(isNormal_veblenWith_zero s.normal (e.pos 0)).map_iSup bddAbove_of_small]
  exact assemble h k (limit_free g fun m=>⟨_,step m,safe m⟩) (.lim _ v g step ranked)

theorem Earlier.build (ih : Earlier (stem++V)) (k : Block V b) : Enters V b := by
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · intro T F z s e w
    rw [hasRankRaw_unique k.rank unit.rank,veblenWith_one s.normal,higher_unit]
    exact s.derivative e w
  have v := k.root.valid
  rw [←List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with z|⟨p,lo,fit,rfl⟩
  · exact ih.up k z
  rcases lo.eq_or_lt with w|l
  · subst p
    obtain ⟨c,j,e⟩ := k.prefix
    have small := ih.short j e (by intro eq;have := congrArg List.length eq;simp at this)
    rw [hasRankRaw_unique k.rank j.first.rank]
    exact small.first j
  exact ih.later k l fit (by simp)

private theorem enter_accessible (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → Reaches P (stem++V) → Enters V b := by
  induction w with
  | intro P _ ih =>
    intro V b k r
    cases r with
    | refl =>
      refine Earlier.build ?_ k
      intro W c q X e z
      exact ih X e q z
    | tail w e => exact ih _ e k w

theorem Block.enters (k : Block V b) : Enters V b :=
  enter_accessible (raw_calls_accessible k.rank) k (.refl _)

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Earlier.prev
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Earlier.up
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Earlier.later
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Earlier.build
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.enters
