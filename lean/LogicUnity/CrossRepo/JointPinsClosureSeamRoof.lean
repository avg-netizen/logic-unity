import LogicUnity.CrossRepo.JointPinsClosureSeamReset

/-!
# The first crossing source reaches the full roof of a moving row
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

variable (U : QuietObstruction q d t δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t δ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t δ)
  (H : ActualMove (botElem hreg) d p j t δ n i x y)
  (L : FirstPass d p r n x y)
include hreg U A D B J Early Rows H L

/-- Every allowed endpoint strictly below the roof loses its level
at a compatible noncofinal parameter. -/
theorem first_pass_no_level (C' : Compatible d u r) (DU : d < u)
    (N : ¬ReachCofinal u u) (R : Reach r l) (T : l ≤ t)
    (LY : l < y n) (End : x i ≤ l ∧ l < y i ∨ j ≤ l) : ¬PrefixLevel u l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rintro ⟨F,FL,Pin⟩
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder u
  let G := insert l F
  have Gbd (z) (m : z ∈ G) : z ≤ l := (Finset.mem_insert.mp m).elim Eq.le (FL _)
  obtain ⟨f,_,P,Fix,Small,_⟩ := first_pass_reply_at_source hreg U A D B J Early Rows H L
    C' DU N K R T (.inr ⟨LY,End⟩) G (fun _ m => (Gbd _ m).trans_lt LY) Gbd
  exact (Pin G (Finset.subset_insert _ _) _ _ _ P (fun _ _ h => Fix _ (h.trans K.le))).not_gt
    (Small _ (Finset.mem_insert_self _ _))

/-- Reaching the moved point alone would leave a maximum strictly
below the roof. A compatible source sharing that maximum restores the
level that the first crossing is forced to lower. -/
theorem first_pass_reaches_roof : Reach r (y n) := by
  have M := surviving_parent_active hreg U A D B J Early Rows H
  have Mr := L.active hreg M
  have dr := Mr.choose_spec.1
  have Rp := L.compatible hreg
  have rT := Rp.le.trans (A.lt.le.trans B)
  have Bound (a) (h : d < a) (g : a ≤ r) (w) (T : Reach a w) :=
    U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans h).le (g.trans rT)) T)
  obtain ⟨l,Top⟩ := bounded_reach_top (Bound _ dr le_rfl)
  have R : Reach r l := Top.1
  have T := Bound _ dr le_rfl _ R
  have jl := Top.2 (reach_trans Rp.reach A.reach)
  have ry := Rp.le.trans_lt (A.lt.trans_le H.roof)
  rcases le_or_gt (y n) l with h|h
  · exact R.lower ry.le h
  by_cases C' : ReachCofinal r r
  · obtain ⟨b,db,br,Tail⟩ := final_top_class hreg Top Bound dr
    obtain ⟨u,bu,ur,Ru,Nu,I⟩ := compatible_child_cofinal hreg U rT Mr C' b br
    have du := db.trans_lt bu
    exact (first_pass_no_level hreg U A D B J Early Rows H L
      ⟨ur.le,Ru,I⟩ du Nu R T h (.inr jl)
      (max_level hreg ((botElem_le hreg _).trans_lt du) (Tail _ bu Ru))).elim
  exact (first_pass_no_level hreg U A D B J Early Rows H L
    (Compatible.refl _ _) dr C' R T h (.inr jl)
    (max_level hreg ((botElem_le hreg _).trans_lt dr) Top)).elim

theorem first_pass_low_roof : y n ≤ t := by
  have M := surviving_parent_active hreg U A D B J Early Rows H
  have dr := (L.active hreg M).choose_spec.1
  have rt := (L.compatible hreg).le.trans (A.lt.le.trans B)
  exact U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans dr).le rt)
    (first_pass_reaches_roof hreg U A D B J Early Rows H L))

/-- For a movement across the window itself, the least rising site
is cofinal in reach, even when it is the parent. -/
theorem first_pass_cofinal (Y : j ≤ y i) : ReachCofinal r r := by
  rcases L.site with E|Pin
  · subst r
    by_contra N
    obtain ⟨z,XZ,Zj,Lev⟩ := levels_to_child hreg U Early Rows D A le_rfl H.parent H.left
    have Zy := Zj.trans_le Y
    have M := surviving_parent_active hreg U A D B J Early Rows H
    exact first_pass_no_level hreg U A D B J Early Rows H L
      (Compatible.refl _ _) M.choose_spec.1 N (A.reach.lower (H.parent.trans XZ) Zj.le)
      (Zj.le.trans B) (Zy.trans (H.row.shape.right _ _ H.index le_rfl)) (.inl ⟨XZ,Zy⟩) Lev
  exact Pin.cofinal

omit L in
theorem moving_roof_below_top : y n ≤ t := by
  obtain ⟨r,P⟩ := first_pass_exists hreg U A D B J Early Rows H
  exact first_pass_low_roof hreg U A D B J Early Rows H P

#print axioms first_pass_no_level
#print axioms first_pass_reaches_roof
#print axioms first_pass_low_roof
#print axioms first_pass_cofinal
#print axioms moving_roof_below_top

end LogicUnity.CrossRepo.JointPinsClosure
