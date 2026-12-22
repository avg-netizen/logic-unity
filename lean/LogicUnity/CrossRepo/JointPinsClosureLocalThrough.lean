import LogicUnity.CrossRepo.JointPinsClosureLocalLanding

/-!
# Protections and finite stops on the entire first exceptional interval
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
variable {a b c d p q t : Ω} {n : ℕ} {m s : Ω} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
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
variable {κ : Ω}
open DotJointPinsReachLimitLeastCase DotJointPinsReachLimitPacketKeep
  DotJointPinsReachLimitRowsOnlyPacketKeep DotJointPinsReachLimitRowsOnlyEscape
  DotJointPinsReachLimitRowsOnlyPlanLower DotJointPinsReachLimitRowsOnlyPlanBuild
  DotJointPinsReachLimitAllOriginFloor
open JointPinsClosureClusterSite
open DotJointPinsReachLimitWeakBasePlan DotJointPinsReachLimitWeakBandLower
  DotJointPinsReachLimitWeakBandRepair
variable {a₀ : Ω}
open DotJointPinsReachLimitCofinalDirect DotJointPinsReachLimitOutgoingHorizon
  DotJointPinsReachLimitGeneralRepair DotJointPinsReachLimitRows
open DotJointPinsReachLimitOriginStopGeometry DotJointPinsReachLimitCapObstruction
  DotJointPinsReachLimitGeometryStopFrontier DotJointPinsReachLimitHeight
  DotJointPinsReachLimitParentHorizonTest DotJointPinsReachLimitLocalFixedStamp
  DotJointPinsReachLimitHighTopRespond DotJointPinsReachLimitRemoteHorizonCore

/-- Everything needed from a completed initial interval in a later
window. The stop is required only when there is a point in the test
domain strictly above c. -/
structure ProtectedThrough (d c t δ : Ω) : Prop where
  low : d ≤ c
  high : c < t
  level : PrefixLevel d c
  closed : ∀ ⦃u z⦄, d < u → u ≤ c → Reach u z → z ≤ c
  stop : ∀ ⦃v j l⦄, d ≤ v → v ≤ c → c < j → j < l → ChainStop d d v l
  fixed : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → c < y n →
    Marked (Response n x y E E) (y n) d d → i < n → d ≤ x i → x i ≤ c → x i = y i

/-- The previously missing stops are those at inactive points above a.
Their first inactive children have maximum reach strictly below w, so
the entire relative test is supplied by LocalWindow. -/
theorem SealedInterior.stop_all (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (M : AnyMotion (o) d a) (D : SealedInterior d a w k c t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (G : d ≤ v) (X : v ≤ c) (C' : c < j) (V : j < l) :
    ChainStop d d v l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases G.eq_or_lt with rfl|G
  · exact .base _ _ _
  obtain ⟨r,K⟩ := exists_covBy_of_noMaxOrder c
  have JT := le_of_not_gt (K.2 (D.strict hreg U M))
  have rl := (le_of_not_gt (K.2 C')).trans_lt V
  have A := D.test.next_parent D.low D.reach K
    ((U.limit.reach hreg U.lt.le).2.lower (G.le.trans (X.trans K.le)) JT)
  apply stop_from_first_inactive hreg U A (.inl rfl) G (X.trans_lt K.lt) JT rl.le (.inl rl)
  · exact fun _ _ h m => D.stop hreg U M Rows K.lt JT rl m (h.trans X)
  intro b db S' R N u _ L H
  have bc := ((reach_le R).trans X).lt_of_ne (fun e => S' ⟨_,e.symm ▸ D.second⟩)
  have bk := (D.second.le_of_lt bc).lt_of_ne (fun e => S' ⟨_,e.symm ▸ D.first⟩)
  have bw := D.first.le_of_lt bk
  obtain ⟨s,Z⟩ := (D.immediate hreg U Rows).geometry hreg U J D.bound b bc S' _ L H
  have sw : s < w := by
    by_contra! h
    have RR := (show Reach b s from Z.top.1).lower bw h
    exact N ((ChainActive.before hreg (.inr (D.pin.active hreg M D.pinLt)) RR db.le).resolve_left db.ne')
  exact ⟨s,Z.top,local_source_relative hreg U Z (sw.trans (D.first.lt.trans D.second.lt)) L.low N⟩

theorem SealedInterior.protectedThrough (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (M : AnyMotion (o) d a) (D : SealedInterior d a w k c t)
    (Early : EarlierSourceGeometry (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ) :
    ProtectedThrough d c t δ :=
  ⟨D.low.le.trans (reach_le D.reach),D.strict hreg U M,D.level hreg U M Rows,
    fun {_ _} => D.test.isolates D.low D.reach,
    fun {_ _ _} => D.stop_all hreg U J M Rows,
    fun {_ _ _ _} => D.marked_fixed hreg U J M Early Rows⟩

#print axioms SealedInterior.stop_all
#print axioms SealedInterior.protectedThrough

end LogicUnity.CrossRepo.JointPinsClosure
