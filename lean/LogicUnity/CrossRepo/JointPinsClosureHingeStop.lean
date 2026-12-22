import LogicUnity.CrossRepo.JointPinsClosureHingeAnchored

/-!
# A finite test against every active displacement of the base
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

variable (U : QuietObstruction q d t δ) (M : AnyMotion (botElem hreg) d a)
  (D : SealedInterior d a w k c t)
  (Rows : ∀ u < a, ¬Step u → AnyMotion (botElem hreg) d u → SourceRow (botElem hreg) d u t δ)

include hreg U M D Rows

/-- The finite test at c still works when the lower endpoint is
allowed to move to any active point. Compose at the middle point
and trim to its successor before invoking minimality. -/
theorem SealedInterior.active_test :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ c) ∧ ∀ ⦃F l f⦄, A ⊆ F → PosCopy l d F f →
      ChainActive (o) d (f d) → c ≤ f c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,p,z,r,db,pc,H,bz,zr,rc,P,R⟩ := D.interval hreg U M
  have bc := reach_le R
  refine ⟨{d,b,p,z,r,c},?_,?_⟩
  · intro x m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [db.le.trans bc,bc,pc,zr.le.trans rc.le,rc.le,le_rfl]
  intro F l f I Q V
  by_contra! L
  have dF : d ∈ F := I (by simp)
  have bF : b ∈ F := I (by simp)
  have pF : p ∈ F := I (by simp)
  have zF : z ∈ F := I (by simp)
  have rF : r ∈ F := I (by simp)
  have cF : c ∈ F := I (by simp)
  have A := H.map Q dF bF pF
  have Y := Q.mono _ dF _ bF db
  have X : AnyMotion (o) d (f b) := by
    rcases V with e|N
    · rw [e] at A Y
      exact ⟨_,A.motion ((botElem_le hreg _).trans_lt U.limit.1) Y⟩
    exact A.active hreg N Y
  have B := Q.mono _ bF _ zF bz
  have Z := Q.mono _ zF _ rF zr
  have T := Q.mono _ rF _ cF rc
  obtain ⟨j,J⟩ := exists_covBy_of_noMaxOrder (f b)
  have K := le_of_not_gt (J.2 (B.trans (Z.trans T)))
  exact D.least hreg U Rows _ L ⟨_,j,_,_,X.choose_spec.1,K,
    QuietObstruction.direct hreg U (X.choose_spec.trim J) (K.trans (L.le.trans D.bound)),
    B,Z,T,P.map Q bF zF cF,Q.keep _ _ _ R (fun _ _ => ⟨bF,cF⟩)⟩

/-- A single point above c in the test domain suffices for a stop
at every active point in the interval. -/
theorem SealedInterior.stop (C' : c < j) (J : j ≤ t) (V : j < l)
    (G : ChainActive (o) d v) (X : v ≤ c) : ChainStop d d v l := by
  classical
  obtain ⟨A,B,H⟩ := D.active_test hreg U M Rows
  have L := D.low.le.trans (reach_le D.reach)
  refine ⟨{d,c,j} ∪ A,?_,?_⟩
  · intro z m
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [L.trans_lt (C'.trans V),C'.trans V,V,(B _ m).trans_lt (C'.trans V)]
  intro F s f I P R
  by_contra! g
  have Z := H (Finset.subset_union_right.trans I) P (G.before hreg R g.le)
  have Y := (U.limit.reach hreg U.lt.le).2.lower (L.trans C'.le) J
  have FR : Reach (f d) (f j) := P.keep _ _ _ Y (fun _ _ => ⟨I (by simp),I (by simp)⟩)
  exact (Z.trans_lt (P.mono _ (I (by simp)) _ (I (by simp)) C')).not_ge
    (D.test.isolates D.low D.reach g ((reach_le R).trans X) FR)

#print axioms SealedInterior.active_test
#print axioms SealedInterior.stop

end LogicUnity.CrossRepo.JointPinsClosure
