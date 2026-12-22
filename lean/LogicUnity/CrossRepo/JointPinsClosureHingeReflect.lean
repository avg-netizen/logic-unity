import LogicUnity.CrossRepo.JointPinsClosureHingeBetween

/-!
# Reflection forces immediate motions at every active source below the first long pin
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

/-- Inside the bound r, a motion from a reached point to an active
source can use just one successor above the input. -/
def ImmediateBelow (z d r : Ω) :=
  ∀ ⦃p v l⦄, AnyMotion z d p → Reach p v → Motion z l p v → l < r → v ⋖ l

theorem SealedInterior.immediate (U : QuietObstruction q d t δ)
    (D : SealedInterior d a w k c t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ) :
    ImmediateBelow (o) d c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro p v l A R N L
  refine ⟨N.hi,?_⟩
  intro z vz zl
  obtain ⟨j,K⟩ := exists_covBy_of_noMaxOrder p
  have jv := le_of_not_gt (K.2 N.1)
  have dp := A.choose_spec.1
  have pv := N.1
  have vc := N.hi.trans L
  have pc := pv.trans vc
  have od := (botElem_le hreg _).trans_lt U.limit.1
  let G : Finset Ω := {o,d,p,j,v,z,l,w}
  have oG : o ∈ G := by simp [G]
  have dG : d ∈ G := by simp [G]
  have pG : p ∈ G := by simp [G]
  have vG : v ∈ G := by simp [G]
  have zG : z ∈ G := by simp [G]
  have lG : l ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  obtain ⟨f,T⟩ := E.respond D.longPin G (by
    intro x h
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [od.trans (dp.trans pc),dp.trans pc,pc,jv.trans_lt vc,vc,zl.trans L,L,
      D.first.lt.trans D.second.lt])
  have P : PosCopy c a G f := ⟨T.mono,T.fix,T.bound,T.keep⟩
  have fo := P.fix _ oG (od.trans D.low)
  have fd := P.fix _ dG D.low
  have fw : f w = a := T.pin 0 (by decide) wG
  have pw := pv.trans_le (D.first.le_of_lt (vz.trans_le (D.second.le_of_lt (zl.trans L))))
  have pa := (P.mono _ pG _ wG pw).trans_eq fw
  have M := (A.choose_spec.trim K).map P oG dG pG (by simp [G])
  rw [fo,fd] at M
  have Y := N.map P oG pG vG lG
  rw [fo] at Y
  have Z : Reach (f p) (f v) := P.keep _ _ _ R (fun _ _ => ⟨pG,vG⟩)
  have H : ¬ f v ⋖ f l := fun h => h.2 (P.mono _ vG _ zG vz) (P.mono _ zG _ lG zl)
  have B := (P.bound _ lG).le.trans D.bound
  have V := B.trans_lt U.base.bound
  have I := Y.hi.le.trans B
  have Mark : Marked (Response 2 (triple (o) (f p) (f l)) (triple (o) (f v) (f l)) E E)
      (f l) d d := by
    by_contra m
    exact H (U.immediate hreg (QuietObstruction.exceptional hreg U Y.2 V (i:=1)
      (by decide) (M.1.trans Y.1).le I m).motion)
  rcases Rows _ pa (no_step_of_reach Z Y.1) ⟨_,M⟩ Y.2 V (i:=1) (by decide) Y.1.le I Z Mark with Q|Q
  · exact Y.1.ne (Q.2 1 (by decide) le_rfl)
  exact H Q.step

#print axioms SealedInterior.immediate

end LogicUnity.CrossRepo.JointPinsClosure
