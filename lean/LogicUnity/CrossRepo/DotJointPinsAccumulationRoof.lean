import LogicUnity.CrossRepo.JointPinsClosureSkipExtend

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationRoof
open JointPinsClosure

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

include hreg in
theorem pin_interval_prefix_fixed (U : QuietObstruction q d t δ)
    (dc₀ : d ≤ c₀) (Act₀ : PrefixLevel d c₀) (B : c ≤ t)
    (H : PinIntervalAbove d c₀ c) (Min : ∀ v < c, ¬PinIntervalAbove d c₀ v) :
    PrefixLevel d c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨A₀, A₀L, A₀T⟩ := Act₀
  obtain ⟨a, p, w, k, c0a, pc, X, aw, wk, kc, P, R⟩ := H
  have da : d < a := dc₀.trans_lt c0a
  have ac := aw.trans (wk.trans kc)
  refine ⟨{d, c₀, a, p, w, k, c} ∪ A₀, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | m
    exacts [(da.trans ac).le, (c0a.trans ac).le, ac.le, pc, (wk.trans kc).le, kc.le, le_rfl,
      (A₀L _ m).trans (c0a.trans ac).le]
  intro F I l v f Q Fix
  have V : ChainActive (o) d (f d) := .inl (Fix _ (I (by simp)) le_rfl)
  by_contra! L
  have dF : d ∈ F := I (by simp)
  have c0F : c₀ ∈ F := I (by simp)
  have aF : a ∈ F := I (by simp)
  have pF : p ∈ F := I (by simp)
  have wF : w ∈ F := I (by simp)
  have kF : k ∈ F := I (by simp)
  have cF : c ∈ F := I (by simp)
  have fc0 : c₀ ≤ f c₀ := A₀T F (Finset.subset_union_right.trans I) l v f Q Fix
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

theorem pin_interval_above_test (U : QuietObstruction q d t δ)
    (dc₀ : d ≤ c₀) (B : c ≤ t)
    (H : PinIntervalAbove d c₀ c) (Min : ∀ v < c, ¬PinIntervalAbove d c₀ v) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ c) ∧
      ∀ ⦃F l f⦄, A ⊆ F → PosCopy l d F f → ChainActive (o) d (f d) →
        c₀ < f d → c ≤ f c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a, p, w, k, c0a, pc, X, aw, wk, kc, P, R⟩ := H
  have da : d < a := dc₀.trans_lt c0a
  have ac := aw.trans (wk.trans kc)
  refine ⟨{d, a, p, w, k, c}, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(da.trans ac).le, ac.le, pc, (wk.trans kc).le, kc.le, le_rfl]
  intro F l f I Q V V₀
  by_contra! L
  have dF : d ∈ F := I (by simp)
  have aF : a ∈ F := I (by simp)
  have pF : p ∈ F := I (by simp)
  have wF : w ∈ F := I (by simp)
  have kF : k ∈ F := I (by simp)
  have cF : c ∈ F := I (by simp)
  have c0fa : c₀ < f a := V₀.trans (Q.mono _ dF _ aF da)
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


theorem fixed_level_to_roof_test {c : Ω} (L : PrefixLevel d c) (dc : d ≤ c) :
    BlockThrough d d c c := by
  classical
  obtain ⟨A, B, T⟩ := L
  refine ⟨insert d A, ?_, ?_⟩
  · intro u m
    rcases Finset.mem_insert.mp m with rfl | m
    exacts [dc, B _ m]
  intro F I v f Q fd _
  exact T F ((Finset.subset_insert _ _).trans I) v d f Q
    (fun z m zd => zd.eq_or_lt.elim (fun e => e ▸ fd) (Q.fix _ m))

/-- Above the fixed-base horizon the first interior roof is the least long
pin above that horizon; the minimization needs only the fixed-base test. -/
theorem sealed_roof_least_fixed (U : QuietObstruction q d t δ)
    (dl : d ≤ l) (L : PrefixLevel d l) (rL : r₀ ≤ l)
    (D : SealedInterior d a w k c t) (Rows : RowsFrom (o) d r₀ a t δ) :
    ∀ v < c, ¬PinIntervalAbove d l v := by
  rintro v VC Hv
  obtain ⟨b, B, Min⟩ := (@wellFounded_lt Ω _ _).has_min {z | PinIntervalAbove d l z} ⟨v, Hv⟩
  have H := (le_of_not_gt (Min _ Hv)).trans_lt VC
  have T := fixed_level_to_roof_test
    (pin_interval_prefix_fixed hreg U dl L (H.le.trans D.bound) B
      (fun _ g m => Min _ m g)) (dl.trans (by
        obtain ⟨u, p, z, m, lu, _, _, uz, zm, mb, _, _⟩ := B
        exact (lu.trans (uz.trans (zm.trans mb))).le))
  have ba := lt_of_not_ge fun h => H.not_ge (T.seals D.low h le_rfl D.reach)
  obtain ⟨r', p, z, m, lr, _, P₀, rz, zm, mb, P, _⟩ := B
  have ra := (rz.trans (zm.trans mb)).trans ba
  have dr := dl.trans_lt lr
  have A : AnyMotion (o) d r' := ⟨_, P₀.motion ((botElem_le hreg _).trans_lt U.limit.1) dr⟩
  have Z := source_row_forces_pin_step hreg U P dr.le rz (H.le.trans D.bound)
    (Rows _ (rL.trans lr.le) ra (no_step_of_reach P.reach rz) A)
  exact Z.2 zm mb

#print axioms pin_interval_prefix_fixed
#print axioms pin_interval_above_test
#print axioms sealed_roof_least_fixed
end LogicUnity.CrossRepo.DotJointPinsAccumulationRoof
