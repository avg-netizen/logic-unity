import LogicUnity.CrossRepo.DotJointPinsAccumulationInnerMin

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationInnerCross
open JointPinsClosure DotJointPinsAccumulationInner DotJointPinsAccumulationInnerMin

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


theorem inner_input_test (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (C0a : r₀ < a)
    (Rows : RowsFrom (o) d r₀ a t δ)
    (P : DirectPin a w c) (R : Reach a c) (AW : a < w) (WK : w < k) (KC : k < c)
    (T : c ≤ t) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ c) ∧
      ∀ ⦃F l f⦄, A ⊆ F → PosCopy l d F f → ChainActive (o) d (f d) →
        r₀ ≤ f r₀ → a ≤ f a := by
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
  intro F l f I D fd fr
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
  have df' := D.mono _ dF _ aF da
  have U' : AnyMotion (o) d (f a) := by
    rcases fd with e | N
    · rw [e] at A df'
      exact ⟨_, A.motion ((botElem_le hreg _).trans_lt U.limit.1) df'⟩
    exact A.active hreg N df'
  have df := U'.choose_spec.1
  have X := P.map D aF wF cF
  have L := D.mono _ aF _ wF AW
  have Y : Reach (f a) (f c) := D.keep _ _ _ R (fun _ _ => ⟨aF, cF⟩)
  have V : f c ≤ t := U.base.top.2 (reach_trans (Reach.lower U.base.top.1
    (U.limit.1.trans df).le (fa.le.trans (AC.le.trans T))) Y)
  have I' := source_row_forces_pin_step hreg U X df.le L V
    (Rows _ rfa fa (no_step_of_reach X.reach L) U')
  exact I'.2 (D.mono _ wF _ kF WK) (D.mono _ kF _ cF KC)


/-- Any marked crossing over the first inner root has an inactive input.
The same finite input test works on fixed responses and rising replies
whose base image is active. -/
theorem no_active_crossing_of_inner_root (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r₀ t δ) (G : SourceGeometry (o) d d r₀ t δ l)
    (Ra : r₀ < a) (M : AnyMotion (o) d a) (ac : Reach a c)
    (Aw : a < w) (Wk : w < k) (Kc : k < c) (L : DirectPin a w c) (ct : c ≤ t)
    (Rows : RowsFrom (o) d r₀ a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (Mx : AnyMotion (o) d (x i))
    (xa : x i ≤ a) (ay : a < y i) (yh : y i ≤ l) (Cy : c < y n)
    (Md : Marked (Response n x y E E) (y n) d d) : False := by
  classical
  have dy := G.parent.lt.trans (Ra.trans ay)
  have Rp := (show Reach r₀ l from G.top.1).lower (Ra.trans ay).le yh
  have yt := yh.trans G.bound
  have Mk := ((G.row.plain hreg PB.no_incoming PB.no_cofinal) e V s (Ra.trans ay).le yt Rp Md).1
  obtain ⟨J, JL, JT⟩ := Mk
  obtain ⟨A, AL, AT⟩ := inner_input_test hreg U M Ra Rows L ac Aw Wk Kc ct
  let F := {d,r₀,a,y i} ∪ (A ∪ J)
  have FL : ∀ z ∈ F, z < y n := by
    intro z m
    simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl) | m | m
    exacts [dy.trans (e.shape.right _ _ s le_rfl), (Ra.trans ay).trans (e.shape.right _ _ s le_rfl),
      ay.trans (e.shape.right _ _ s le_rfl), e.shape.right _ _ s le_rfl,
      (AL _ m).trans_lt Cy, JL _ m]
  have dni : d ∈ F := by simp [F]
  have ani : a ∈ F := by simp [F]
  have yni : y i ∈ F := by simp [F]
  have AF : A ⊆ F := fun _ m => by simp [F, m]
  have JF : J ⊆ F := fun _ m => by simp [F, m]
  have no_reply {f : Ω → Ω} (P : Response n x y E E F f) (Q : PosCopy (x n) d F f)
      (Afd : ChainActive (o) d (f d)) : False := by
    have fr := JT _ _ P JF
    have t₁ := AT AF Q Afd fr
    have t₂ := (Q.mono _ ani _ yni ay).trans_eq (P.pin _ s.le yni)
    exact xa.not_gt (t₁.trans_lt t₂)
  have N : ¬FixThrough d n x y := by
    intro H
    obtain ⟨f, P, Fix⟩ := H F FL
    exact no_reply P ⟨P.mono, fun _ m z => Fix _ m z.le, P.bound, P.keep⟩
      (.inl (Fix _ dni le_rfl))
  obtain ⟨f, P, Q, db, _, R, _⟩ := rising_replies hreg U e V s dy yt Md N F FL
  exact no_reply P Q (ChainActive.before hreg (.inr Mx) R db.le)

#print axioms inner_input_test
#print axioms no_active_crossing_of_inner_root
end LogicUnity.CrossRepo.DotJointPinsAccumulationInnerCross
