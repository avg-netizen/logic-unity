import LogicUnity.CrossRepo.JointPinsClosureSeamRoof

/-!
# Reduction to a crossed child with replies fixing the entire strict prefix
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

include hreg U A D B J Early Rows H in
/-- When the output is internal, move the window to the landing child.
The output and the complete original E row are unchanged. -/
theorem move_at_crossed_child :
    ∃ a v, p ≤ a ∧ v ≤ j ∧ v ≤ y i ∧ ChainActive (o) d a ∧ ReachParent a v ∧
      ActualMove (o) d a v t δ n i x y := by
  rcases le_or_gt j (y i) with Y|Y
  · exact ⟨p,j,le_rfl,le_rfl,Y,D,A,H⟩
  obtain ⟨a,pa,M,X,R,_⟩ := internal_landing hreg U A D B J Early H Y
  have Mark : SourceMark d a n x y := by
    rcases M with e|Ma
    · have E := le_antisymm pa (e.le.trans D.low)
      exact E ▸ H.parentMarked
    exact actual_move_marks_every_active_source_reaching_output hreg Rows H X Ma R.reach
  have Top := H.row.shape.right _ _ H.index le_rfl
  refine ⟨a,y i,pa,Y.le,le_rfl,M,R,H.row,H.bound,Top.le,.inl Top,H.index,X,H.move,
    H.move,R.reach,H.inside,H.baseMarked,Mark,?_⟩
  rintro ⟨g,M',b,h,P,N⟩
  exact H.noEscape ⟨g,M',b,h.trans Y.le,P,N⟩

variable (L : FirstPass d p r n x y) (Y : j ≤ y i)
include hreg U A D B J Early Rows H L Y

/-- On arbitrary finite tests the first rising origin itself moves,
while every strictly smaller parameter can be fixed simultaneously. -/
theorem first_pass_strict (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) r F f ∧
      p < f r ∧ Reach (f r) (x i) ∧ f r < x i := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have M := surviving_parent_active hreg U A D B J Early Rows H
  have Mr := L.active hreg M
  have dr := Mr.choose_spec.1
  have Q := first_pass_cofinal hreg U A D B J Early Rows H L Y
  have R := first_pass_reaches_roof hreg U A D B J Early Rows H L
  have T := first_pass_low_roof hreg U A D B J Early Rows H L
  let W := insert d (F.filter (· < r))
  have NE : W.Nonempty := Finset.insert_nonempty _ _
  have b : W.max' NE < r := (Finset.mem_insert.mp (W.max'_mem NE)).elim
    (fun E => E.trans_lt dr) (fun m => (Finset.mem_filter.mp m).2)
  obtain ⟨u,h,ur,Ru,N,I⟩ := compatible_child_cofinal hreg U ((reach_le R).trans T) Mr Q _ b
  have du := (W.le_max' _ (Finset.mem_insert_self _ _)).trans_lt h
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder u
  obtain ⟨f,Resp,Pos,Fix,_,Rise⟩ := first_pass_reply_at_source hreg U A D B J Early Rows H L
    ⟨ur.le,Ru,I⟩ du N K R T (.inl rfl) F FL (fun _ m => (FL _ m).le)
  refine ⟨f,Resp,⟨Pos.mono,?_,Pos.bound,Pos.keep⟩,Rise ur⟩
  intro z m g
  exact Fix _ (((W.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨m,g⟩))).trans h.le).trans K.le)

omit Y in
theorem first_pass_no_pin_to_input : ¬PinnedFrom d r (x i) := by
  intro Pin
  have Rx := H.left
  have Rp := (L.compatible hreg).le
  obtain ⟨T,TL,TT⟩ := DotJointPinsReachLimitRowsOnlyOriginStop.origin_stops_from_rows_only
    hreg U A D B H.roof H.openRoof Rows H.parent Rx Rp Pin
  classical
  obtain ⟨f,R,P,FD,FP,Fp,Fr,_,Rx',_,Marks,_⟩ := first_pass_reply hreg U A D B J Early Rows H L T TL
  exact Fr.not_ge (TT ⟨fun _ m => m,P,FD,FP,Fp,Marks⟩ Rx')

#print axioms move_at_crossed_child
#print axioms first_pass_strict
#print axioms first_pass_no_pin_to_input

end LogicUnity.CrossRepo.JointPinsClosure
