import LogicUnity.CrossRepo.JointPinsClosureHingeBranch

/-!
# A lower movement gives replies taking the whole interval into an inactive branch
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {n : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)
variable {α β χ : Ω}
open DotJointPinsReachLimitEarlyGeometry DotJointPinsReachLimitGeometryWindow
  DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanLower DotJointPinsReachLimitPlanPinnedFix
  DotJointPinsReachLimitRowsOnlyRepair DotJointPinsReachLimitRowsOnlyLeastCase
  DotJointPinsReachLimitAncestralRestore DotJointPinsReachLimitMovingWindow
  DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOriginOrder
  DotJointPinsReachLimitAncestorCatalog DotJointPinsReachLimitRestoreOrigin
  DotJointPinsReachLimitPlanBuild
open DotJointPinsReachLimitHighLanding DotJointPinsReachLimitInputGraphCover
  DotJointPinsReachLimitLandingPrefixRepair DotJointPinsReachLimitOutputHorizon
  DotJointPinsReachLimitCapParameter DotJointPinsReachLimitExactLandingAlternative
  DotJointPinsReachLimitHighParentCopy DotJointPinsReachLimitGeometryOriginCap
open DotJointPinsReachLimitAncestralCase DotJointPinsReachLimitPivot
  DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitStopFrontier
  DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitLocalOriginCap
  DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitRowsOnlyWeakRepair
open DotJointPinsReachLimitNormalizeStop
open DotJointPinsReachLimitIntegratedEFrontier DotJointPinsReachLimitGeometryInterior
  DotJointPinsReachLimitCoreReduction DotJointPinsReachLimitPathTrap
  DotJointPinsReachLimitCofinalRankFrontier
open JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
open DotJointPinsReachLimitRowsOnlyInteriorTop DotJointPinsReachLimitSingleOrigin
  DotJointPinsReachLimitNonstepRepair DotJointPinsReachLimitMark
  DotJointPinsReachLimitOriginReset DotJointPinsReachLimitRowInduction
  DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainTail

include hreg in
theorem rising_replies (U : QuietObstruction q d t δ) (e : E n x y)
    (V : y n < δ) (s : i < n) (g : d < y i) (Y : y i ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d)
    (N : ¬FixThrough d n x y) (F : Finset Ω) (L : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      d < f d ∧ f d < x i ∧ Reach (f d) (x i) ∧ f (y i) = x i := by
  classical
  unfold FixThrough at N
  push Not at N
  obtain ⟨A,H,Z⟩ := N
  let G := {d,y i} ∪ (A ∪ F)
  have c := e.shape.right _ _ s le_rfl
  have T : d ∈ G := by simp [G]
  have I : y i ∈ G := by simp [G]
  have A' : A ⊆ G := fun _ m => by simp [G,m]
  have J : F ⊆ G := fun _ m => by simp [G,m]
  obtain ⟨f,P,Q,B⟩ := U.local_respond e V s g.le Y Md G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m|m
    exacts [g.trans c,c,H _ m,L _ m])
  have R := Q.restrict A'
  obtain ⟨z,m,Z',E'⟩ := Z f
    ⟨R.mono,fun _ m => P.fix _ (A' m),fun _ h m => P.pin _ h (A' m),R.bound,R.keep⟩
  have X := P.pin _ s.le I
  have G' := Q.restrict J
  have W : Reach (f d) (f (y i)) :=
    Q.keep _ _ _ ((U.limit.reach hreg U.lt.le).2.lower g.le Y) (fun _ _ => ⟨T,I⟩)
  rw [X] at W
  refine ⟨f,⟨G'.mono,fun _ m => P.fix _ (J m),fun _ h m => P.pin _ h (J m),G'.bound,G'.keep⟩,
    G',B.lt_of_ne ?_,(P.mono _ T _ I g).trans_eq X,W,X⟩
  obtain rfl := Z'.eq_or_lt.resolve_right fun e => E' (Q.fix _ (A' m) e)
  exact Ne.symm E'

variable (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (M : AnyMotion (botElem hreg) d a) (D : SealedInterior d a w k c t)
  (Early : EarlierSourceGeometry (botElem hreg) d a t δ)
  (Rows : ∀ u < a, ¬Step u → AnyMotion (botElem hreg) d u → SourceRow (botElem hreg) d u t δ)
  (e : E n x y) (V : y n < δ) (s : i < n) (g : d ≤ x i) (X : x i ≤ c)
  (m : x i < y i) (C' : c < y n)
  (Md : Marked (Response n x y E E) (y n) d d)

include hreg U J M D Early Rows e V s g X m C' Md

/-- Testing the reached endpoint forces its image at most c whether
the row ends at the successor of c or higher up. -/
theorem SealedInterior.rising (F : Finset Ω) (L : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      d < f d ∧ f d < x i ∧ Reach (f d) (x i) ∧ f (y i) = x i ∧
      f c ≤ c ∧ (ChainActive (o) d (f d) → f c = c) := by
  classical
  obtain ⟨A,H,T⟩ := D.active_test hreg U M Rows
  have dc := D.low.trans_le (reach_le D.reach)
  have N : ¬FixThrough d n x y := fun z => m.ne (D.fixed hreg U J M Early Rows e C' z s X)
  have Y := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans g) (X.trans D.bound)
  let G := {d,c} ∪ (A ∪ F)
  obtain ⟨f,P,Q,B,Z,R,I⟩ := rising_replies hreg U e V s (g.trans_lt m) Y Md N G (by
    intro z b
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at b
    rcases b with (rfl|rfl)|b|b
    exacts [dc.trans C',C',(H _ b).trans_lt C',L _ b])
  have W : Reach (f d) (f c) := Q.keep _ _ _ ((U.limit.reach hreg U.lt.le).2.lower dc.le D.bound)
    (fun _ _ => ⟨by simp [G],by simp [G]⟩)
  have K := D.test.isolates D.low D.reach B (Z.le.trans X) W
  have F' : F ⊆ G := fun _ b => by simp [G,b]
  have G' := Q.restrict F'
  exact ⟨f,⟨G'.mono,fun _ b => P.fix _ (F' b),fun _ h b => P.pin _ h (F' b),G'.bound,G'.keep⟩,
    G',B,Z,R,I,K,fun h => le_antisymm K (T (fun _ b => by simp [G,b]) Q h)⟩

theorem SealedInterior.no_stop : ¬ChainStop d d (x i) (y n) := by
  rintro ⟨A,H,T⟩
  obtain ⟨_,_,P,L,_,R,_⟩ := D.rising hreg U J M Early Rows e V s g X m C' Md A H
  exact L.not_ge (T (Finset.Subset.refl _) P R)

#print axioms rising_replies
#print axioms SealedInterior.rising
#print axioms SealedInterior.no_stop

end LogicUnity.CrossRepo.JointPinsClosure
