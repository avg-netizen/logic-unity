import LogicUnity.CrossRepo.JointPinsClosureSeamLevel
import LogicUnity.CrossRepo.DotJointPinsReachLimitExactLandingAlternative

/-!
# Exact responses on the landing parent contradict relative levels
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

variable (U : QuietObstruction q d t δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t δ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t δ)
  (H : ActualMove (botElem hreg) d p j t δ n i x y)

include hreg U A D B J Early H in
/-- The inactive cap in the landing argument is strictly below j.
The window roof itself is therefore enough to force activity. -/
theorem internal_landing (Y : y i < j) :
    ∃ a, p ≤ a ∧ ChainActive (botElem hreg) d a ∧ a ≤ x i ∧ ReachParent a (y i) ∧ Step (y i) := by
  classical
  obtain ⟨r,⟨XR,RY⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {r | x i < r ∧ Reach r (y i)} ⟨y i,H.move,reach_refl _⟩
  have PX := H.parent.trans_lt XR
  have PR := H.reach.lower PX.le (reach_le RY)
  have N : ¬ReachCofinal r r := by
    intro Q
    obtain ⟨a,Xa,AR,R⟩ := Q _ XR
    exact Min _ ⟨Xa,reach_trans R RY⟩ AR
  obtain ⟨a,Pa,Ar⟩ := reach_parent_of_gap hreg PR PX N
  have Ax := le_of_not_gt (fun X => Min _ ⟨X,reach_trans Ar.reach RY⟩ Ar.lt)
  have M : ChainActive (botElem hreg) d a := by
    rcases split_actual_input hreg U A D B Pa (Ax.trans_lt H.left) with W|⟨v,b,Pv,Mv,Vb,Rb,Nb⟩
    · exact W
    have R := reach_trans Rb (reach_trans Ar.reach RY)
    have bX := (reach_le Rb).trans Ax
    have Bj := bX.trans_lt H.left
    obtain ⟨l,G⟩ := Early _ Bj (no_step_of_reach R (bX.trans_lt H.move)) _ Mv Vb
    have Lj : l < j := lt_of_not_ge fun W => A.gap _ (Pv.trans_lt Vb.lt) Bj
      ((show Reach b l from G.top.1).lower Bj.le W)
    have Db := Mv.low.trans_lt Vb.lt
    exact (H.move.ne ((G.row.ordinary hreg Nb Db).quiet hreg U J Db Nb G.top
      (Lj.trans_le B) H.row H.bound H.index bX (G.top.2 R) (Lj.trans_le H.roof))).elim
  have rj := (reach_le RY).trans_lt Y
  have Sr : Step r := by
    by_contra N
    obtain ⟨_,G⟩ := Early _ rj N _ M Ar
    rcases G.row H.row H.bound H.index (reach_le RY) H.inside RY H.baseMarked with ⟨_,E⟩|Esc
    · exact H.move.ne (E _ H.index.le XR.le)
    obtain ⟨a,L,P,No⟩ := Esc.unmarked
    exact H.noEscape ⟨Esc.step,Esc.active,a,L.trans rj.le,P,No⟩
  have Eq := (reach_le RY).eq_or_lt.resolve_right (fun X => no_step_of_reach RY X Sr)
  exact ⟨a,Pa,M,Ax,Eq ▸ Ar,Eq ▸ Sr⟩

include hreg U A D B Rows H in
theorem exact_landing_of_parent (P : ExactSupport d p n x y)
    (pa : p ≤ a) (M : ChainActive (botElem hreg) d a) (X : a ≤ x i) (R : ReachParent a (y i)) :
    ExactSupport d a n x y := by
  classical
  obtain ⟨W,WL,WT⟩ := exact_parent_protects_landing_source hreg U A D B Rows H
    pa M X H.move R (reach_refl _)
  intro F FL
  obtain ⟨f,Q,Z,T,E⟩ := P (W ∪ F) (fun _ h => (Finset.mem_union.mp h).elim (WL _) (FL _))
  have fa := WT Q Z Finset.subset_union_left E
  have I : F ⊆ W ∪ F := Finset.subset_union_right
  have Q' := Z.restrict I
  exact ⟨f,⟨Q'.mono,fun _ m => Q.fix _ (I m),fun _ v m => Q.pin _ v (I m),Q'.bound,Q'.keep⟩,Q',T,fa⟩

include hreg U A D B Early Rows H in
theorem no_exact_landing (M : ChainActive (botElem hreg) d a) (X : a ≤ x i)
    (R : ReachParent a r) (Y : r ≤ j) (W : x i < r) (L : r ≤ y i)
    (T : Reach a (y i)) (Exact : a ≠ d → ExactSupport d a n x y) : False := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨z,Xz,zr,P⟩ := levels_to_child hreg U Early Rows M R Y X W
  have zy := zr.trans_le L
  by_cases E : a = d
  · exact actual_move_cannot_cross_prefix_through_d hreg U A D B Early Rows H E.le Xz zy P
  have Ma := M.resolve_left E
  have Q := actual_move_marks_every_active_source_reaching_output hreg Rows H X Ma T
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder a
  exact exact_active_support_excludes_prefix_crossing hreg U Ma (X.trans_lt H.left)
    K Rows H X T Q (Exact E) K.le Xz zy P

include hreg U A D B J Early Rows H in
/-- Every actual move requires its parent to rise. If the landing
is below j, first transport exactness to its own parent. -/
theorem no_exact_parent (P : ExactSupport d p n x y) : False := by
  rcases lt_or_ge (y i) j with Y|Y
  · obtain ⟨a,pa,M,X,R,_⟩ := internal_landing hreg U A D B J Early H Y
    exact no_exact_landing hreg U A D B Early Rows H M X R Y.le H.move le_rfl
      R.reach (fun _ => exact_landing_of_parent hreg U A D B Rows H P pa M X R)
  exact no_exact_landing hreg U A D B Early Rows H D H.parent A le_rfl H.left Y
    H.reach (fun _ => P)

#print axioms internal_landing
#print axioms exact_landing_of_parent
#print axioms no_exact_landing
#print axioms no_exact_parent

end LogicUnity.CrossRepo.JointPinsClosure
