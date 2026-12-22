import LogicUnity.CrossRepo.JointPinsClosureHingeChild

/-!
# The inner failure has a genuine movement at a row below the long pin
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
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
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

theorem InnerFailure.idle_through (H : InnerFailure (o) d a p b v l w)
    (G : b ≤ u) (Y : u ≤ l) : ¬AnyMotion (o) d u := by
  have db := H.active.choose_spec.1.trans H.parent.lt
  intro M
  exact H.idle ((ChainActive.before hreg (.inr M)
    ((show Reach b l from H.top.1).lower G Y) db.le).resolve_left db.ne')

theorem InnerFailure.move (U : QuietObstruction q d t δ) (D : SealedInterior d a w k c t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (H : InnerFailure (o) d a p b v l w) :
    ∃ n i x y, ActualMove (o) d p b t δ n i x y ∧ y n ≤ l := by
  classical
  by_contra N
  have db := H.active.choose_spec.1.trans H.parent.lt
  have Rl : Reach b l := H.top.1
  have lc := H.below.trans (D.first.lt.trans D.second.lt)
  have T := lc.le.trans D.bound
  apply H.failure
  suffices W : RootControl b b l from
    W.last_test hreg ((botElem_le hreg _).trans_lt db) H.long.le H.top
  refine ⟨Or.inl rfl,Rl,?_⟩
  intro n x y i e L B s g
  have Y := (e.shape.right _ _ s le_rfl).le.trans B
  have R := Rl.lower g Y
  have Rt := reach_trans H.parent.reach R
  have V := B.trans_lt (T.trans_lt U.base.bound)
  have Z := H.idle_through hreg g Y
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra A
    exact Z ⟨_,(QuietObstruction.exceptional hreg U e V s
      (db.le.trans g) (Y.trans T) A).motion⟩
  obtain ⟨Pm,Eq⟩ := D.inside_row hreg U Rows H.active e (B.trans_lt lc) s Rt Z
  have K (m) (r : m ≤ i) (X : x m < b) : x m = y m := by
    have r' := r.trans s.le
    rcases le_or_gt (x m) p with h|h
    · exact Eq _ r' h
    have YM := r.eq_or_lt.elim (fun z => (congrArg y z).le)
      (fun z => (e.shape.right _ _ z s.le).le)
    have RM := Rt.lower (h.le.trans (e.shape.le _ r')) YM
    refine (e.shape.le _ r').eq_or_lt.resolve_right fun t => ?_
    refine N ⟨n,m,x,y,⟨e,V,L.le,.inl L,r.trans_lt s,h.le,X,t,RM,YM.trans
      (Y.trans T),Md,Pm,?_⟩,B⟩
    intro A
    rcases r.eq_or_lt with rfl|h
    · exact Z A.active
    exact A.step.2 (e.shape.right _ _ h s.le) (e.shape.right _ _ s le_rfl)
  have X := le_of_not_gt fun h => h.not_ge (g.trans_eq (K _ le_rfl h).symm)
  have W := H.parent.mark e s X R Pm.here
  refine ⟨W,?_⟩
  intro m r a
  rcases a.eq_or_lt with E'|h
  · exact marked_finite e W r (E'.symm ▸ FiniteLayer.base _)
  exact K _ (le_of_not_gt fun z => h.not_ge (X.trans (e.shape.left _ _ z r).le)) h

/-- A marked drop in the sealed interval would force a second
strict drop witnessed entirely below w. -/
theorem SealedInterior.drop_again (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (M : AnyMotion (o) d a) (D : SealedInterior d a w k c t)
    (Early : EarlierSourceGeometry (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (g : d ≤ x i) (X : x i ≤ c)
    (m : x i < y i) (C' : c < y n)
    (Md : Marked (Response n x y E E) (y n) d d) :
    ∃ p b l n' i' x' y', InnerFailure (o) d a p b (x i) l w ∧
      ActualMove (o) d p b t δ n' i' x' y' ∧ y' n' ≤ l := by
  obtain ⟨p,b,l,H⟩ := D.inner_failure hreg U J M Early Rows e V s g X m C' Md
  obtain ⟨n',i',x',y',G⟩ := H.move hreg U D Rows
  exact ⟨_,_,_,_,_,_,_,H,G⟩

#print axioms InnerFailure.idle_through
#print axioms InnerFailure.move
#print axioms SealedInterior.drop_again

end LogicUnity.CrossRepo.JointPinsClosure
