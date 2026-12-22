import LogicUnity.CrossRepo.JointPinsClosureHingeStop

/-!
# Extending the stop across inactive branches with earlier geometry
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

/-- The step from an active ancestor to a general point needs a
relative test only at its first inactive descendant. -/
theorem stop_from_first_inactive (U : QuietObstruction q d t δ)
    (A : ReachParent p j) (D : ChainActive (o) d p) (pv : p < v) (V : v < j) (B : j ≤ t)
    (C' : j ≤ c) (N : j < c ∨ ¬Step j)
    (Active : ∀ z, p ≤ z → z ≤ v → ChainActive (o) d z → ChainStop d p z c)
    (E' : ∀ b, p < b → ¬Step b → Reach b v → ¬AnyMotion (o) d b →
      ∀ u, p ≤ u → ChainActive (o) d u → ReachParent u b →
        ∃ l, IsGreatest {z | Reach b z} l ∧ RelativeBlock b l l) :
    ChainStop d p v c := by
  have dv := D.low.trans_lt pv
  have R := A.reach.lower pv.le V.le
  have L := (U.limit.reach hreg U.lt.le).2.lower dv.le (V.le.trans B)
  obtain ⟨u,M⟩ := moving_maximum hreg ((botElem_le hreg _).trans_lt U.limit.1) L
  have Y : p ≤ u := D.elim (fun e => e.le.trans M.lower) (M.greatest _ R)
  have X := reach_le M.reaches
  have Uu : ChainActive (o) d u :=
    M.lower.eq_or_lt.elim (fun r => Or.inl r.symm) (fun r => Or.inr (M.moves r))
  have SU := Active _ Y X Uu
  rcases X.eq_or_lt with rfl|h
  · exact SU
  obtain ⟨b,G,F,T⟩ := first_reaching h
  have AU : ReachParent u b := ⟨G,M.reaches.lower G.le (reach_le T),F⟩
  have Nb : ¬AnyMotion (o) d b := fun Q => G.not_ge (M.greatest _ T Q)
  have Vb := (reach_le T).trans_lt V
  by_cases Sb : Step b
  · have Bv := (reach_le T).eq_or_lt.resolve_right fun H => no_step_of_reach T H Sb
    subst v
    exact SU.step hreg U Uu.low AU Sb V B C' N
  obtain ⟨l,Top,Rel⟩ := E' _ (Y.trans_lt G) Sb T Nb _ Y Uu AU
  have bl := reach_le (show Reach b l from Top.1)
  have lj : l < j := lt_of_not_ge fun X =>
    A.gap _ (Y.trans_lt G) Vb ((show Reach b l from Top.1).lower Vb.le X)
  exact SU.branch hreg U Uu.low AU T Top lj B C' N
    (.of_relative (Uu.low.trans_lt G) bl Rel)

variable (U : QuietObstruction q d t δ) (M : AnyMotion (botElem hreg) d a)
  (D : SealedInterior d a w k c t)
  (Early : EarlierSourceGeometry (botElem hreg) d a t δ)
  (Rows : ∀ u < a, ¬Step u → AnyMotion (botElem hreg) d u → SourceRow (botElem hreg) d u t δ)
include hreg U M D Early Rows

theorem SealedInterior.stop_below (K : c ⋖ j) (V : j < l)
    (G : d ≤ v) (X : v ≤ a) : ChainStop d d v l := by
  have JT := le_of_not_gt (K.2 (D.strict hreg U M))
  have AC := reach_le D.reach
  rcases X.eq_or_lt with rfl|X
  · exact D.stop hreg U M Rows K.lt JT V (.inr M) AC
  rcases G.eq_or_lt with rfl|G
  · exact .base _ _ _
  have A := D.test.next_parent D.low D.reach K
    ((U.limit.reach hreg U.lt.le).2.lower (D.low.le.trans (AC.trans K.le)) JT)
  apply stop_from_first_inactive hreg U A (.inl rfl) G (X.trans_le (AC.trans K.le))
    JT V.le (.inl V)
  · exact fun _ _ h m => D.stop hreg U M Rows K.lt JT V m (h.trans (X.le.trans AC))
  intro b _ S' R N u _ L H
  obtain ⟨s,Z⟩ := Early b ((reach_le R).trans_lt X) S' _ L H
  exact ⟨s,Z.top,SourceGeometry.relative hreg U Z L.low N⟩

#print axioms stop_from_first_inactive
#print axioms SealedInterior.stop_below

end LogicUnity.CrossRepo.JointPinsClosure
