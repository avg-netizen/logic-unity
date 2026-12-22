import LogicUnity.CrossRepo.JointPinsClosureHingeReply

/-!
# Only a jump from at least the upper pin into an inactive point can remain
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

variable (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (M : AnyMotion (botElem hreg) d a) (D : SealedInterior d a w k c t)
  (Early : EarlierSourceGeometry (botElem hreg) d a t δ)
  (Rows : ∀ u < a, ¬Step u → AnyMotion (botElem hreg) d u → SourceRow (botElem hreg) d u t δ)
  (e : E n x y) (V : y n < δ) (s : i < n) (g : d ≤ x i) (X : x i ≤ c)
  (m : x i < y i) (C' : c < y n)
  (Md : Marked (Response n x y E E) (y n) d d)

include hreg U J M D Early Rows e V s g X m C' Md


theorem SealedInterior.input :
    w ≤ y i := by
  classical
  by_contra! h
  have qx := U.limit.1.trans_le g
  have yc := h.trans (D.first.lt.trans D.second.lt)
  have L : Motion q c (x i) (y i) := by
    refine ⟨m,unfold_E.mpr ⟨trip_shape qx m.le yc,?_⟩⟩
    intro F low
    let G := {c,q} ∪ F
    have I : F ⊆ G := Finset.subset_union_right
    have cG : c ∈ G := by simp [G]
    obtain ⟨f,_,P,_,_,_,Y,Z,_⟩ := D.rising hreg U J M Early Rows e V s g X m C' Md G (by
      intro z b
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at b
      rcases b with (rfl|rfl)|b
      exacts [C',qx.trans (X.trans_lt C'),(low _ b).trans C'])
    have T := P.restrict I
    refine ⟨f,T.mono,fun _ b h => T.fix _ b (h.trans U.limit.1),?_,
      fun _ b => (P.mono _ (I b) _ cG (low _ b)).trans_le Z,T.keep⟩
    intro j h b
    interval_cases j
    exacts [P.fix q (by simp [G]) U.limit.1,Y,(lt_irrefl c (low _ b)).elim]
  exact quiet_pair_low (D.quiet hreg U M) D.first D.second L qx.le h

theorem SealedInterior.inactive :
    ¬AnyMotion (o) d (x i) := by
  classical
  intro A
  exact m.ne (D.hold hreg (D.quiet hreg U M) U.limit.1 e s (U.limit.1.trans_le g) X (by
    intro F L
    let G := insert q (insert (y i) F)
    have yc := e.shape.right _ _ s le_rfl
    obtain ⟨f,_,P,B,_,R,Y,_,H⟩ := D.rising hreg U J M Early Rows e V s g X m C' Md G (by
      intro z b
      simp only [G,Finset.mem_insert] at b
      rcases b with rfl|rfl|b
      exacts [U.limit.1.trans ((g.trans_lt m).trans yc),yc,(L _ b).trans_lt C'])
    have P' : PosCopy (x n) q G f :=
      ⟨P.mono,fun _ b h => P.fix _ b (h.trans U.limit.1),P.bound,P.keep⟩
    exact ⟨f,P'.restrict (Finset.subset_insert _ _),
      P.fix _ (by simp [G]) U.limit.1,Y,H (ChainActive.before hreg (.inr A) R B.le)⟩))

theorem SealedInterior.output :
    x i < w := by
  classical
  by_contra! h
  have Q := D.pin.active hreg M D.pinLt
  have dc := D.low.trans_le (reach_le D.reach)
  have wc := D.first.lt.trans D.second.lt
  let G : Finset Ω := {d,w,k,c}
  have dG : d ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  have kG : k ∈ G := by simp [G]
  have cG : c ∈ G := by simp [G]
  have K : ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, PosCopy (x n) d F f ∧ f (y i) = x i ∧ f c = c := by
    intro F L
    obtain ⟨u,_,E,B',_,S',I,Z'',H'⟩ := D.rising hreg U J M Early Rows e V s g X m C' Md
      (G ∪ F) (by
        intro z b
        rcases Finset.mem_union.mp b with b|b
        · simp only [G,Finset.mem_insert,Finset.mem_singleton] at b
          rcases b with rfl|rfl|rfl|rfl
          exacts [dc.trans C',wc.trans C',D.second.lt.trans C',C']
        exact L _ b)
    have P' := E.restrict (show G ⊆ G ∪ F from Finset.subset_union_left)
    have U' := D.first.le_of_lt ((P'.mono _ wG _ kG D.first.lt).trans_le
      (D.second.le_of_lt ((P'.mono _ kG _ cG D.second.lt).trans_le Z'')))
    exact ⟨u,E.restrict Finset.subset_union_right,I,H' (ChainActive.before hreg (.inr Q) (S'.lower
      ((P'.mono _ dG _ wG (D.low.trans D.pinLt)).le.trans U') h) B'.le)⟩
  exact m.ne (D.hold hreg (D.quiet hreg U M) U.limit.1 e s (U.limit.1.trans_le g) X (by
    intro F L
    obtain ⟨u,P,I,W⟩ := K (insert q (insert (y i) F)) (by
      intro z b
      simp only [Finset.mem_insert] at b
      rcases b with rfl|rfl|b
      exacts [U.limit.1.trans (dc.trans C'),e.shape.right _ _ s le_rfl,(L _ b).trans_lt C'])
    have Q' := P.restrict (show insert (y i) F ⊆ _ from Finset.subset_insert _ _)
    exact ⟨u,⟨Q'.mono,fun _ b H => Q'.fix _ b (H.trans U.limit.1),Q'.bound,Q'.keep⟩,
      P.fix _ (by simp) U.limit.1,I,W⟩))

#print axioms SealedInterior.input
#print axioms SealedInterior.inactive
#print axioms SealedInterior.output

end LogicUnity.CrossRepo.JointPinsClosure
