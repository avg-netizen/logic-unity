import LogicUnity.CrossRepo.DotJointPinsAccumulationThinFrontier

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationInner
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


theorem inner_long_pin_block (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (C0a : r₀ < a)
    (Rows : RowsFrom (o) d r₀ a t δ)
    (P : DirectPin a w c) (R : Reach a c) (AW : a < w) (WK : w < k) (KC : k < c)
    (T : c ≤ t) : BlockThrough d r₀ a c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, G⟩ := exists_covBy_of_noMaxOrder a
  have da := M.choose_spec.1
  have WC := WK.trans KC
  have AC := AW.trans WC
  have PC := le_of_not_gt (G.2 AC)
  have Z := QuietObstruction.direct hreg U (M.choose_spec.trim G) (PC.trans T)
  refine ⟨{d, r₀, a, p, w, k, c}, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(da.trans AC).le, (C0a.trans AC).le, AC.le, PC, WC.le, KC.le, le_rfl]
  intro F I l f D fd fr
  have dF : d ∈ F := I (by simp)
  have rF : r₀ ∈ F := I (by simp)
  have aF : a ∈ F := I (by simp)
  have pF : p ∈ F := I (by simp)
  have wF : w ∈ F := I (by simp)
  have kF : k ∈ F := I (by simp)
  have cF : c ∈ F := I (by simp)
  by_contra! fa
  have rfa : r₀ ≤ f a := fr.trans (D.mono _ rF _ aF C0a).le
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


/-- Relative sealing of an inner long-pin interval. The unique reach of r
itself is not cut at c; only roots strictly above r are sealed. -/
theorem inner_cap (H : BlockThrough d r₀ a c) (dr : d ≤ r₀)
    (ra : r₀ < a) (ac : Reach a c) (ru : r₀ < u) (uc : u ≤ c) (R : Reach u j) : j ≤ c := by
  classical
  rcases le_or_gt u a with ua | au
  · obtain ⟨A, AL, AT⟩ := H
    by_contra! cj
    let T := {d, r₀, a} ∪ A
    have dc := dr.trans (ru.le.trans uc)
    have rc := ru.le.trans uc
    obtain ⟨f, F'⟩ := R.respond T (by
      intro z m
      simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with (rfl | rfl | rfl) | m
      exacts [dc.trans_lt cj, rc.trans_lt cj, (reach_le ac).trans_lt cj, (AL _ m).trans_lt cj])
    have fd : f d = d := F'.fix _ (by simp [T]) (dr.trans_lt ru)
    have fr : f r₀ = r₀ := F'.fix _ (by simp [T]) ru
    have P : PosCopy u d T f := ⟨F'.mono, fun _ m hh => F'.fix _ m (hh.trans (dr.trans_lt ru)), F'.bound, F'.keep⟩
    exact (F'.bound a (by simp [T])).not_ge
      (ua.trans (AT _ Finset.subset_union_right _ _ P fd fr.ge))
  · by_contra! cj
    obtain ⟨A, AL, AT⟩ := H
    let T := {d, r₀, a} ∪ A
    have Q := reach_trans (ac.lower au.le uc) R
    obtain ⟨f, F'⟩ := Q.respond T (by
      intro z m
      simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with (rfl | rfl | rfl) | m
      exacts [(dr.trans ra.le).trans_lt ((reach_le ac).trans_lt cj),
        ra.trans ((reach_le ac).trans_lt cj),(reach_le ac).trans_lt cj,(AL _ m).trans_lt cj])
    have fd : f d = d := F'.fix _ (by simp [T]) (dr.trans_lt ra)
    have fr : f r₀ = r₀ := F'.fix _ (by simp [T]) ra
    have P : PosCopy a d T f := ⟨F'.mono, fun _ m hh => F'.fix _ m (hh.trans (dr.trans_lt ra)), F'.bound, F'.keep⟩
    exact (F'.bound a (by simp [T])).not_ge (AT _ Finset.subset_union_right _ _ P fd fr.ge)

/-- A long pin inside the maximal component has an exact local roof with
an r-conditional blocker, even though the absolute d-level test is absent. -/
theorem inner_roof_relative (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r₀ t δ)
    (G : SourceGeometry (o) d d r₀ t δ l) (Ra : r₀ < a) (ah : a ≤ l)
    (M : AnyMotion (o) d a) (I : InteriorE d a t δ) (Rows : RowsFrom (o) d r₀ a t δ) :
    ∃ w k c, a < w ∧ w ⋖ k ∧ k ⋖ c ∧ c ≤ l ∧ Reach a c ∧
      DirectPin a w c ∧ BlockThrough d r₀ a c ∧
      (∀ u z, r₀ < u → u ≤ c → Reach u z → z ≤ c) := by
  obtain ⟨n, x, y, i, w, k, e, s, R, Y, V, AW, WY, K, KY, P, Ka, Md, Marks, Wm, First⟩ := I.witness
  obtain ⟨H, Pin, Ra', T⟩ := thin_skip_interior_roof_exact hreg U M I.reachLimit I.origins
    (PB.rows_before Rows Ra.le le_rfl) e V s R Y AW WY K KY P Ka Md Marks Wm First
  have B := inner_long_pin_block hreg U M Ra Rows Pin Ra' AW K.lt H.lt T
  have top := G.top.2 (reach_trans ((show Reach r₀ l from G.top.1).lower Ra.le ah) Ra')
  exact ⟨w,k,y n,AW,K,H,top,Ra',Pin,B,
    fun _ _ ru uc R' => inner_cap B G.parent.lt.le Ra Ra' ru uc R'⟩

#print axioms inner_long_pin_block
#print axioms inner_cap
#print axioms inner_roof_relative
end LogicUnity.CrossRepo.DotJointPinsAccumulationInner
