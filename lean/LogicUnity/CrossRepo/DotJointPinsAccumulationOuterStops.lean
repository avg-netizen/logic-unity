import LogicUnity.CrossRepo.DotJointPinsAccumulationRoof

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationOuterStops
open JointPinsClosure DotJointPinsAccumulationRoof

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c c₀ d p q t : Ω} {n : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r r₀ δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}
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


variable {h : Ω}

theorem image_base_above_horizon (P : ProtectedBelow (o) d r₀ t δ)
    (G : SourceGeometry (o) d d r₀ t δ h) (hv : h < v) (db : d < b)
    (R : Reach b v) : h < b := by
  by_contra! bh
  have rb : r₀ ≤ b := P.source_above (G.longer.le.trans hv.le) db R
  exact hv.not_ge (G.top.2 (reach_trans ((show Reach r₀ h from G.top.1).lower rb bh) R))

variable (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (PB : ProtectedBelow (botElem hreg) d r₀ t δ)
  (G : SourceGeometry (botElem hreg) d d r₀ t δ h)
  (Hol : PrefixLevel d h) (ha : h < a)
  (M : AnyMotion (botElem hreg) d a) (D : SealedInterior d a w k c t)
  (Early : EarlierSourceGeometryFrom (botElem hreg) d r₀ a t δ)
  (Rows : RowsFrom (botElem hreg) d r₀ a t δ)

include hreg U J PB G Hol ha M D Early Rows in
theorem outer_active_stop (C' : c < j) (J' : j ≤ t) (V : j < l)
    (Act : ChainActive (o) d v) (X : v ≤ c) : ChainStop d d v l := by
  classical
  have ra := G.longer.trans ha
  have ac := reach_le D.reach
  have dc := D.low.le.trans ac
  have dh := G.parent.lt.le.trans G.longer.le
  rcases le_or_gt v h with vh | hv
  · obtain ⟨r', rr', r'a, R, W⟩ := D.entry_from hreg U J PB ra Early Rows
    have hr' := image_base_above_horizon (hreg := hreg) PB G (ha.trans_le ac) W.parent.lt R
    exact skip_geometry_stops hreg U PB (W.bound.trans_lt U.base.bound) W.parent W.active rr'
      W.bound W.earlier W.controls.rows Act.low (vh.trans_lt hr')
      ((reach_le R).trans (C'.trans V).le) (.inl ((reach_le R).trans_lt (C'.trans V)))
  have Long := D.interval_above hreg U ha M
  have Min := sealed_roof_least_fixed hreg U dh Hol G.longer.le D Rows
  obtain ⟨A, AL, AT⟩ := pin_interval_above_test hreg U dh D.bound Long Min
  refine ⟨{d,c,j} ∪ A, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl) | m
    exacts [dc.trans_lt (C'.trans V), C'.trans V, V, (AL _ m).trans_lt (C'.trans V)]
  intro F s f I P R
  by_contra! db
  have hb := image_base_above_horizon (hreg := hreg) PB G hv db R
  have Z := AT (Finset.subset_union_right.trans I) P (Act.before hreg R db.le) hb
  have DC := (U.limit.reach hreg U.lt.le).2.lower (dc.trans C'.le) J'
  have FR : Reach (f d) (f j) := P.keep _ _ _ DC (fun _ _ => ⟨I (by simp), I (by simp)⟩)
  exact (Z.trans_lt (P.mono _ (I (by simp)) _ (I (by simp)) C')).not_ge
    (D.test.isolates D.low D.reach db ((reach_le R).trans X) FR)

include hreg U J PB G Hol ha M D Early Rows in
theorem outer_stop_all
    (Dv : d ≤ v) (X : v ≤ c) (C' : c < j) (V : j < l) :
    ChainStop d d v l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Ra := G.longer.trans ha
  rcases lt_or_ge v r₀ with vr | rv
  · exact PB.stop Dv vr (Ra.le.trans ((reach_le D.reach).trans C'.le)) (.inl V)
  rcases Dv.eq_or_lt with rfl | dv
  · exact .base _ _ _
  obtain ⟨r, K⟩ := exists_covBy_of_noMaxOrder c
  have JT := le_of_not_gt (K.2 (D.strict hreg U M))
  have rl := (le_of_not_gt (K.2 C')).trans_lt V
  have A := D.test.next_parent D.low D.reach K
    ((U.limit.reach hreg U.lt.le).2.lower (dv.le.trans (X.trans K.le)) JT)
  apply stop_from_first_inactive hreg U A (.inl rfl) dv (X.trans_lt K.lt) JT rl.le (.inl rl)
  · exact fun _ _ h m => outer_active_stop hreg U J PB G Hol ha M D Early Rows K.lt JT rl m (h.trans X)
  intro b db S' R N u _ L H
  have rb : r₀ ≤ b := PB.source_above rv db R
  have bc := ((reach_le R).trans X).lt_of_ne (fun e => S' ⟨_, e.symm ▸ D.second⟩)
  have bk := (D.second.le_of_lt bc).lt_of_ne (fun e => S' ⟨_, e.symm ▸ D.first⟩)
  have bw := D.first.le_of_lt bk
  obtain ⟨s, Z⟩ := (D.immediate_from hreg U Ra Rows).geometry hreg U PB J D.bound b rb bc S' _ L H
  have sw : s < w := by
    by_contra! h
    have RR := (show Reach b s from Z.top.1).lower bw h
    exact N ((ChainActive.before hreg (.inr (D.pin.active hreg M D.pinLt)) RR db.le).resolve_left db.ne')
  exact ⟨s, Z.top, local_source_relative hreg U Z (sw.trans (D.first.lt.trans D.second.lt)) L.low N⟩


#print axioms image_base_above_horizon
#print axioms outer_active_stop
#print axioms outer_stop_all
end LogicUnity.CrossRepo.DotJointPinsAccumulationOuterStops
