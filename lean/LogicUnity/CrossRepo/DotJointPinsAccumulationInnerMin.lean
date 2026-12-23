import LogicUnity.CrossRepo.DotJointPinsAccumulationInner

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationInnerMin
open JointPinsClosure DotJointPinsAccumulationInner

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


theorem inner_pin_roof_test (U : QuietObstruction q d t δ)
    (dc₀ : d ≤ c₀) (B : c ≤ t)
    (H : PinIntervalAbove d c₀ c) (Min : ∀ v < c, ¬PinIntervalAbove d c₀ v) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ c) ∧
      ∀ ⦃F l f⦄, A ⊆ F → PosCopy l d F f → ChainActive (o) d (f d) →
        c₀ ≤ f c₀ → c ≤ f c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a, p, w, k, c0a, pc, X, aw, wk, kc, P, R⟩ := H
  have da : d < a := dc₀.trans_lt c0a
  have ac := aw.trans (wk.trans kc)
  refine ⟨{d, c₀, a, p, w, k, c}, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(da.trans ac).le, (c0a.trans ac).le, ac.le, pc, (wk.trans kc).le, kc.le, le_rfl]
  intro F l f I Q V fc0
  by_contra! L
  have dF : d ∈ F := I (by simp)
  have c0F : c₀ ∈ F := I (by simp)
  have aF : a ∈ F := I (by simp)
  have pF : p ∈ F := I (by simp)
  have wF : w ∈ F := I (by simp)
  have kF : k ∈ F := I (by simp)
  have cF : c ∈ F := I (by simp)
  have c0fa : c₀ < f a := fc0.trans_lt (Q.mono _ c0F _ aF c0a)
  have A := X.map Q dF aF pF
  have Y := Q.mono _ dF _ aF da
  have Act_fa : AnyMotion (o) d (f a) := by
    rcases V with e | N
    · rw [e] at A Y
      exact ⟨_, A.motion ((botElem_le hreg _).trans_lt U.limit.1) Y⟩
    exact A.active hreg N Y
  have B' := Q.mono _ aF _ wF aw
  have Z' := Q.mono _ wF _ kF wk
  have T' := Q.mono _ kF _ cF kc
  obtain ⟨j, J⟩ := exists_covBy_of_noMaxOrder (f a)
  have K := le_of_not_gt (J.2 (B'.trans (Z'.trans T')))
  exact Min _ L ⟨_, j, _, _, c0fa, K,
    QuietObstruction.direct hreg U (Act_fa.choose_spec.trim J) (K.trans (L.le.trans B)),
    B', Z', T', P.map Q aF wF cF, Q.keep _ _ _ R (fun _ _ => ⟨aF, cF⟩)⟩


/-- The first long pin inside the component has the minimum roof above the
component base, once that base rather than the original d is pinned. -/
theorem first_inner_roof_min (U : QuietObstruction q d t δ)
    (dr : d ≤ r₀) (Ra : r₀ < a) (ac : Reach a c) (ct : c ≤ t)
    (Rows : RowsFrom (o) d r₀ a t δ) :
    ∀ v < c, ¬PinIntervalAbove d r₀ v := by
  rintro v vc Hv
  obtain ⟨b, B, Min⟩ := (@wellFounded_lt Ω _ _).has_min {z | PinIntervalAbove d r₀ z} ⟨v, Hv⟩
  have bc := (le_of_not_gt (Min _ Hv)).trans_lt vc
  obtain ⟨T, L, AT⟩ := inner_pin_roof_test hreg U dr (bc.le.trans ct) B (fun _ g m => Min _ m g)
  have Bl : BlockThrough d r₀ b b := ⟨T, L, fun _ I _ _ P fd fr => AT I P (.inl fd) fr⟩
  have rb : r₀ < b := by
    obtain ⟨r', p, z, u, rr', _, _, rz, zu, ub, _, _⟩ := B
    exact rr'.trans (rz.trans (zu.trans ub))
  have ba := lt_of_not_ge fun ab => bc.not_ge (inner_cap Bl dr rb
    (reach_refl b) Ra ab ac)
  obtain ⟨r', p, z, u, rr', _, H, rz, zu, ub, P, _⟩ := B
  have r'a := (rz.trans (zu.trans ub)).trans ba
  have dr' := dr.trans_lt rr'
  have A : AnyMotion (o) d r' := ⟨_, H.motion ((botElem_le hreg _).trans_lt U.limit.1) dr'⟩
  have Z := source_row_forces_pin_step hreg U P dr'.le rz (bc.le.trans ct)
    (Rows _ rr'.le r'a (no_step_of_reach P.reach rz) A)
  exact Z.2 zu ub

#print axioms inner_pin_roof_test
#print axioms first_inner_roof_min
end LogicUnity.CrossRepo.DotJointPinsAccumulationInnerMin
