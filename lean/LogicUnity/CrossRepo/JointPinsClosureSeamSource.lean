import LogicUnity.CrossRepo.JointPinsClosureSeamImage

/-!
# All pins at the first compatible source start in the fixed prefix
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

/-- A first compatible source exists below any active upper bound.
Proper pins from above p would themselves be earlier such sources. -/
theorem least_compatible_source (U : QuietObstruction q d t δ) (dp : d ≤ p)
    (pv : p < v) (vt : v ≤ t) (M : AnyMotion (o) d v) :
    ∃ u, p < u ∧ Compatible d u v ∧ AnyMotion (o) d u ∧ ¬ReachCofinal u u ∧
      ∀ z, PinnedFrom d z u → z ≤ p := by
  let X := {z | p < z ∧ Compatible d z v}
  obtain ⟨u,⟨pu,Cu⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min X ⟨v,pv,Compatible.refl _ _⟩
  have du := dp.trans_lt pu
  have Mu := (ChainActive.before hreg (.inr M) Cu.reach du.le).resolve_left du.ne'
  refine ⟨u,pu,Cu,Mu,?_,fun z P => le_of_not_gt fun pz =>
    Min _ ⟨pz,(Compatible.origin hreg P).trans Cu⟩ P.lt⟩
  intro Q
  obtain ⟨a,pa,au,R,_,I⟩ := compatible_child_cofinal hreg U (Cu.le.trans vt) Mu Q p pu
  exact Min _ ⟨pa,Compatible.trans ⟨au.le,R,I⟩ Cu⟩ au

variable (U : QuietObstruction q d t δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t δ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t δ)
  (H : ActualMove (botElem hreg) d p j t δ n i x y)
  (L : FirstPass d p r n x y) (V : LeastImage p r (x i) v n x y)
include hreg U A D B J Early Rows H L V

omit J in
/-- The least rising source cannot pin to its limiting image. The
finite stop for that very pin would put the image back below p. -/
theorem first_image_unpinned : ¬PinnedFrom d r v := by
  classical
  intro Pin
  have Rp := (L.compatible hreg).le
  have Vj := V.below.trans_lt H.left
  obtain ⟨T,TL,TT⟩ := DotJointPinsReachLimitRowsOnlyOriginStop.origin_stops_from_rows_only
    hreg U A D B H.roof H.openRoof Rows V.strict.le Vj Rp Pin
  let F := {d,r,p} ∪ T
  have Py := A.lt.trans_le H.roof
  obtain ⟨f,_,P,Fr,R,_,fv⟩ := V.bound F (by
    intro z m
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [D.low.trans_lt Py,Rp.trans_lt Py,Py,TL _ m])
  have Q : PosCopy (x n) d F f :=
    ⟨P.mono,fun _ m h => P.fix _ m (h.trans Pin.low),P.bound,P.keep⟩
  have c (z) (m : z ∈ F) (Z : z ≤ p) : z ≤ f z := by
    rcases lt_trichotomy z r with E|E|E
    · exact (P.fix _ m E).ge
    · exact Z.trans (Fr.le.trans_eq (congrArg f E).symm)
    exact Z.trans (Fr.trans (P.mono _ (by simp [F]) _ m E)).le
  have fd := P.fix _ (by simp [F]) Pin.low
  exact Fr.not_ge (TT ⟨Finset.subset_union_right,Q,fd.ge,fd.le.trans D.low,
    c _ (by simp [F]) le_rfl,fun _ m Z _ => c _ (Finset.mem_union_right _ m) Z.le⟩
    (R.lower fv V.below))

/-- In particular there is a source with no exceptional origin at
or above r. Only points strictly below r have to stay fixed. -/
theorem first_image_source :
    ∃ u, p < u ∧ Reach u v ∧ AnyMotion (o) d u ∧ ¬ReachCofinal u u ∧
      ∀ z, PinnedFrom d z u → z < r := by
  have M := first_pass_image_active hreg U A D B J Early Rows H L V
  have N := first_image_unpinned hreg U A D B Early Rows H L V
  obtain ⟨u,pu,Q,Mu,NC,Old⟩ := least_compatible_source hreg U D.low V.strict
    (V.below.trans (H.left.le.trans B)) M
  refine ⟨u,pu,Q.reach,Mu,NC,?_⟩
  intro z P
  have zp := Old _ P
  have Pv := Q.inherit _ P
  rcases lt_trichotomy z r with h|h|h
  · exact h
  · exact (N (h ▸ Pv)).elim
  rcases L.site with E|Pin
  · exact (h.not_ge (zp.trans_eq E.symm)).elim
  have R := Pv.reach.lower zp V.strict.le
  exact (N (pinned_trans hreg (Pin.trim hreg h R) Pv)).elim

#print axioms least_compatible_source
#print axioms first_image_unpinned
#print axioms first_image_source

end LogicUnity.CrossRepo.JointPinsClosure
