import LogicUnity.CrossRepo.JointPinsClosureSeamStrict

/-!
# Choosing the first upper bound of the rising image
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

/-- Each finite test below the roof admits a reply fixing the strict
prefix below r with the image of r in the indicated interval. -/
def ImageBound (p r b v : Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) r F f ∧
      p < f r ∧ Reach (f r) b ∧ f r < b ∧ f r ≤ v

structure LeastImage (p r b v : Ω) (n : ℕ) (x y : ℕ → Ω) : Prop where
  bound : ImageBound p r b v n x y
  least : ∀ a < v, ¬ImageBound p r b a n x y
  below : v ≤ b

theorem LeastImage.strict (V : LeastImage p r b v n x y) : p < v := by
  obtain ⟨_,_,_,H,_,_,T⟩ := V.bound ∅ (by simp)
  exact H.trans_le T

/-- One may require the image to lie past any given lower bound
without losing the prescribed finite test. -/
theorem LeastImage.above (V : LeastImage p r b v n x y)
    (h : a < v) (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) r F f ∧
      p < f r ∧ Reach (f r) b ∧ f r < b ∧ f r ≤ v ∧ a < f r := by
  classical
  have N := V.least _ h
  unfold ImageBound at N
  push Not at N
  obtain ⟨W,WL,WT⟩ := N
  obtain ⟨f,Q,P,X,R,B',Y⟩ := V.bound (W ∪ F)
    (fun _ m => (Finset.mem_union.mp m).elim (WL _) (FL _))
  exact ⟨f,restrict_positive_reply Q P Finset.subset_union_right,P.restrict Finset.subset_union_right,
    X,R,B',Y,WT f (restrict_positive_reply Q P Finset.subset_union_left)
      (P.restrict Finset.subset_union_left) X R B'⟩

include hreg in
theorem LeastImage.reach (V : LeastImage p r b v n x y) : Reach v b := by
  by_contra N
  apply N
  refine ReachCofinal.closed hreg ?_ V.strict V.below
  intro a h
  obtain ⟨f,_,_,_,R,_,fv,g⟩ := V.above h ∅ (by simp)
  exact ⟨_,g,fv.lt_of_ne (fun e => N (e ▸ R)),R⟩

/-- If the source is not reach-cofinal, the limiting image is
attained on every test when that source equals the bound. -/
theorem LeastImage.at_source (V : LeastImage p r b v n x y)
    (U' : Reach u v) (N : ¬ReachCofinal u u)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) r F f ∧
      u ≤ f r ∧ f r ≤ v ∧ f r < b ∧ Reach (f r) b := by
  unfold ReachCofinal at N
  push Not at N
  obtain ⟨a,au,H⟩ := N
  obtain ⟨f,Q,P,_,R,B',fv,g⟩ := V.above (au.trans_le (reach_le U')) F FL
  exact ⟨f,Q,P,le_of_not_gt (fun h => H _ g h
    (R.lower h.le ((reach_le U').trans V.below))),fv,B',R⟩

variable (U : QuietObstruction q d t δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t δ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t δ)
  (H : ActualMove (botElem hreg) d p j t δ n i x y)
  (L : FirstPass d p r n x y)
include hreg U A D B J Early Rows H L

theorem first_pass_image (Y : j ≤ y i) : ∃ v, LeastImage p r (x i) v n x y := by
  have W : ImageBound p r (x i) (x i) n x y := by
    intro F FL
    obtain ⟨f,R,P,Fr,Rx,Fx⟩ := first_pass_strict hreg U A D B J Early Rows H L Y F FL
    exact ⟨f,R,P,Fr,Rx,Fx,Fx.le⟩
  obtain ⟨v,Q,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {z | ImageBound p r (x i) z n x y} ⟨_,W⟩
  exact ⟨v,Q,fun _ h W' => Min _ W' h,le_of_not_gt (Min _ W)⟩

theorem first_pass_image_active (V : LeastImage p r (x i) v n x y) :
    AnyMotion (o) d v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Q := V.strict
  have vj := V.below.trans_lt H.left
  rcases split_actual_input hreg U A D B Q.le vj with M|⟨a,b,pa,Ma,Ab,Rb,Nb⟩
  · exact M.resolve_left (D.low.trans_lt Q).ne'
  have Mr := L.active hreg (surviving_parent_active hreg U A D B J Early Rows H)
  have Dr := Mr.choose_spec.1
  have Rp := (L.compatible hreg).le
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder r
  have Kx := le_of_not_gt (K.2 (Rp.trans_lt H.parent_strict))
  have Y := Kx.trans_lt (H.move.trans (H.row.shape.right _ _ H.index le_rfl))
  have T := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (Kx.trans (H.move.le.trans H.inside))
  let F : Finset Ω := {d,r,k}
  obtain ⟨f,_,P,Bf,fv,_,RX⟩ := V.at_source Rb Ab.no_cofinal F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    exacts [Dr.trans (K.lt.trans Y),K.lt.trans Y,Y])
  have dF : d ∈ F := by simp [F]
  have T' := T.map P dF (by simp [F]) (by simp [F])
  rw [P.fix _ dF Dr] at T'
  have Db := D.low.trans_lt (pa.trans_lt Ab.lt)
  have Mf : AnyMotion (o) d (f r) := ⟨_,T'.motion ((botElem_le hreg _).trans_lt U.limit.1)
    (Db.trans_le Bf)⟩
  have Z := Rb.lower Bf fv
  exact (Nb ((ChainActive.before hreg (.inr Mf) Z Db.le).resolve_left Db.ne')).elim

#print axioms LeastImage.strict
#print axioms LeastImage.above
#print axioms LeastImage.reach
#print axioms LeastImage.at_source
#print axioms first_pass_image
#print axioms first_pass_image_active

end LogicUnity.CrossRepo.JointPinsClosure
