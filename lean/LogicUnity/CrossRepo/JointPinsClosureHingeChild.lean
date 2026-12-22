import LogicUnity.CrossRepo.JointPinsClosureHingeInsideRow

/-!
# A remaining landing forces failure of a relative test strictly inside the pin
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

/-- A reach child of an active source with no further activity on
its interval. The failure concerns arbitrary finite positive tests. -/
structure InnerFailure (z d a p b v l w : Ω) : Prop where
  parent : ReachParent p b
  active : AnyMotion z d p
  above : a ≤ p
  covers : Reach b v
  top : IsGreatest {z | Reach b z} l
  below : l < w
  long : b < l
  idle : ¬AnyMotion z d b
  failure : ¬RelativeBlock b l l

variable (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (M : AnyMotion (botElem hreg) d a) (D : SealedInterior d a w k c t)
  (Early : EarlierSourceGeometry (botElem hreg) d a t δ)
  (Rows : ∀ u < a, ¬Step u → AnyMotion (botElem hreg) d u → SourceRow (botElem hreg) d u t δ)
  (e : E n x y) (V : y n < δ) (s : i < n) (g : d ≤ x i) (X : x i ≤ c)
  (m : x i < y i) (C' : c < y n)
  (Md : Marked (Response n x y E E) (y n) d d)

include hreg U J M D Early Rows e V s g X m C' Md


theorem SealedInterior.inner_failure :
    ∃ p b l, InnerFailure (o) d a p b (x i) l w := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have B := D.above hreg U J M Early Rows e V s g X m C' Md
  have W := D.output hreg U J M Early Rows e V s g X m C' Md
  have N := D.inactive hreg U J M Early Rows e V s g X m C' Md
  have od := (botElem_le hreg _).trans_lt U.limit.1
  have R := (U.limit.reach hreg U.lt.le).2
  obtain ⟨p,H⟩ := moving_maximum hreg od (R.lower g (X.trans D.bound))
  have L := H.greatest _ (D.reach.lower B.le X) M
  have dp := D.low.trans_le L
  have Mp := H.moves dp
  have px := (reach_le H.reaches).lt_of_ne fun t => N (t ▸ Mp)
  obtain ⟨b,pb,Gap,Rb⟩ := first_reaching px
  have A : ReachParent p b := ⟨pb,H.reaches.lower pb.le (reach_le Rb),Gap⟩
  have db := dp.trans pb
  have bx := reach_le Rb
  have Nb : ¬AnyMotion (o) d b := fun h => pb.not_ge (H.greatest _ Rb h)
  obtain ⟨l,Top⟩ := bounded_reach_top (fun z (h : Reach b z) =>
    D.test.isolates D.low D.reach db (bx.trans X) h)
  have Rl : Reach b l := Top.1
  have bl := reach_le Rl
  have lw : l < w := by
    by_contra! h
    exact Nb ((ChainActive.before hreg (.inr (D.pin.active hreg M D.pinLt))
      (Rl.lower (bx.trans W.le) h) db.le).resolve_left db.ne')
  have Fail : ¬RelativeBlock b l l := by
    rintro ⟨T,TL,Test⟩
    obtain ⟨r,K⟩ := exists_covBy_of_noMaxOrder l
    have rw := le_of_not_gt (K.2 lw)
    have wy := D.first.lt.trans (D.second.lt.trans C')
    let G := {d,b,l,r} ∪ T
    have dG : d ∈ G := by simp [G]
    have bG : b ∈ G := by simp [G]
    have rG : r ∈ G := by simp [G]
    obtain ⟨f,_,P,af,fx,Z,_,_,_,Q⟩ := D.inside hreg U J M Early Rows e V s g X m C' Md G (by
      intro z h
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with (rfl|rfl|rfl|rfl)|h
      exacts [D.low.trans (D.pinLt.trans wy),bl.trans_lt (lw.trans wy),lw.trans wy,
        rw.trans_lt wy,(TL _ h).trans_lt (lw.trans wy)])
    have X' : b ≤ f d := by
      by_contra! h
      have L' := Z.lower h.le bx
      have Y := le_of_not_gt (fun g => A.gap _ g h L')
      exact Q ((ChainActive.before hreg (.inr Mp) (L'.lower Y pb.le)
        (D.low.trans af).le).resolve_left (D.low.trans af).ne')
    have Z' := Test _ Finset.subset_union_right _ _ _ P (X'.trans (P.mono _ dG _ bG db).le)
    have R' := R.lower (db.le.trans (bl.trans K.le))
      (rw.trans (D.first.le.trans (D.second.le.trans D.bound)))
    have T' : Reach (f d) (f r) := P.keep _ _ _ R' (fun _ _ => ⟨dG,rG⟩)
    exact (Z'.trans_lt (P.mono _ (by simp [G]) _ rG K.lt)).not_ge
      (Top.2 (reach_trans (Rb.lower X' fx.le) T'))
  exact ⟨p,b,l,A,Mp,L,Rb,Top,lw,bl.lt_of_ne (fun t => by subst l; exact Fail (.base _)),Nb,Fail⟩

#print axioms SealedInterior.inner_failure

end LogicUnity.CrossRepo.JointPinsClosure
