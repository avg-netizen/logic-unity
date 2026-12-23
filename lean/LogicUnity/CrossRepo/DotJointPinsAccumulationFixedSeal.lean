import LogicUnity.CrossRepo.JointPinsClosureSkipExtend

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationFixedSeal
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

theorem long_pin_block_fixed (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (Act₀ : PrefixLevel d c₀) (C0step : ∀ u, c₀ < u → r₀ ≤ u) (C0a : c₀ < a)
    (Rows : RowsFrom (o) d r₀ a t δ)
    (P : DirectPin a w c) (R : Reach a c) (AW : a < w) (WK : w < k) (KC : k < c)
    (T : c ≤ t) : BlockThrough d d a c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, G⟩ := exists_covBy_of_noMaxOrder a
  obtain ⟨A₀, A₀L, A₀T⟩ := Act₀
  have da := M.choose_spec.1
  have WC := WK.trans KC
  have AC := AW.trans WC
  have PC := le_of_not_gt (G.2 AC)
  have Z := QuietObstruction.direct hreg U (M.choose_spec.trim G) (PC.trans T)
  refine ⟨{d, c₀, a, p, w, k, c} ∪ A₀, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | m
    exacts [(da.trans AC).le, (C0a.trans AC).le, AC.le, PC, WC.le, KC.le, le_rfl,
      (A₀L _ m).trans (C0a.trans AC).le]
  intro F I l f D fd _
  have dF : d ∈ F := I (by simp)
  have c0F : c₀ ∈ F := I (by simp)
  have aF : a ∈ F := I (by simp)
  have pF : p ∈ F := I (by simp)
  have wF : w ∈ F := I (by simp)
  have kF : k ∈ F := I (by simp)
  have cF : c ∈ F := I (by simp)
  by_contra! fa
  have fc0 : c₀ ≤ f c₀ := A₀T F (Finset.subset_union_right.trans I) l d f D
    (fun z hz zd => zd.eq_or_lt.elim (fun e => e.symm ▸ fd) (D.fix _ hz))
  have rfa : r₀ ≤ f a := C0step _ (fc0.trans_lt (D.mono _ c0F _ aF C0a))
  have A := Z.map D dF aF pF
  rw [fd] at A
  have df := fd.symm.trans_lt (D.mono _ dF _ aF da)
  have U' : AnyMotion (o) d (f a) :=
    ⟨_, A.motion ((botElem_le hreg _).trans_lt U.limit.1) df⟩
  have X := P.map D aF wF cF
  have L := D.mono _ aF _ wF AW
  have Y : Reach (f a) (f c) := D.keep _ _ _ R (fun _ _ => ⟨aF, cF⟩)
  have V : f c ≤ t := U.base.top.2 (reach_trans (Reach.lower U.base.top.1
    (U.limit.1.trans df).le (fa.le.trans (AC.le.trans T))) Y)
  have I' := source_row_forces_pin_step hreg U X df.le L V
    (Rows _ rfa fa (no_step_of_reach X.reach L) U')
  exact I'.2 (D.mono _ wF _ kF WK) (D.mono _ kF _ cF KC)

theorem interior_sealed_fixed (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (Ra : r₀ < a) (M : AnyMotion (o) d a)
    (Act₀ : PrefixLevel d c₀) (C0step : ∀ u, c₀ < u → r₀ ≤ u) (C0a : c₀ < a)
    (I : InteriorE d a t δ) (Rows : RowsFrom (o) d r₀ a t δ) :
    ∃ w k c, SealedInterior d a w k c t := by
  obtain ⟨n, x, y, i, w, k, e, s, R, Y, V, AW, WY, K, KY, P, Ka, Md, Marks, Wm, First⟩ := I.witness
  obtain ⟨H, Pin, Ra', T⟩ := skip_interior_roof_exact hreg U M I.reachLimit I.origins
    (PB.rows_before Rows Ra.le le_rfl) e V s R Y AW WY K KY P Ka Md Marks Wm First
  exact ⟨w, k, y n, M.choose_spec.1, AW, K, H, P, Pin, Ra', T,
    long_pin_block_fixed hreg U M Act₀ C0step C0a Rows Pin Ra' AW K.lt H.lt T, I.origins⟩


#print axioms long_pin_block_fixed
#print axioms interior_sealed_fixed
end LogicUnity.CrossRepo.DotJointPinsAccumulationFixedSeal
