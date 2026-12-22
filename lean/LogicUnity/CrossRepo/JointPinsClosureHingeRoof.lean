import LogicUnity.CrossRepo.JointPinsClosureHingeCopy

/-!
# The interior obstruction has exactly two points above the pin, both reached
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
open DotJointPinsReachLimitIntegratedEFrontier DotJointPinsReachLimitGeometryInterior
  DotJointPinsReachLimitCoreReduction DotJointPinsReachLimitPathTrap
  DotJointPinsReachLimitCofinalRankFrontier
open JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
open DotJointPinsReachLimitRowsOnlyInteriorTop DotJointPinsReachLimitSingleOrigin
  DotJointPinsReachLimitNonstepRepair DotJointPinsReachLimitMark
  DotJointPinsReachLimitOriginReset DotJointPinsReachLimitRowInduction
  DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainTail

/-- Two simultaneous images suffice for a direct pin *and* for reach
at the roof just above the pair. -/
theorem AdjacentCopies.extend (D : AdjacentCopies a w k p)
    (AW : a < w) (K : w ⋖ k) (H : k ⋖ c) (R : Reach a w) :
    DirectPin a w c ∧ Reach a c := by
  classical
  have WC := K.lt.trans H.lt
  constructor
  · refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
    · intro i r h l
      obtain rfl : i = 0 := by omega
      obtain rfl : r = 1 := by omega
      exact AW.trans WC
    · intro i r h l
      obtain rfl : i = 0 := by omega
      obtain rfl : r = 1 := by omega
      exact WC
    · intro i l
      interval_cases i
      exacts [AW.le,le_rfl]
    intro F L
    obtain ⟨f,P,X,_⟩ := D F (fun _ m => H.le_of_lt (L _ m))
    refine ⟨f,P.mono,P.fix,?_,fun _ m => (P.bound _ m).trans WC,P.keep⟩
    intro i l m
    interval_cases i
    exacts [X,(lt_irrefl c (L _ m)).elim]
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => (AW.trans WC).le⟩,?_⟩
  intro F L
  obtain ⟨f,P,_,_⟩ := D F (fun _ m => H.le_of_lt (L _ m))
  obtain ⟨g,T⟩ := R.respond (F.image f) (by
    intro z m
    obtain ⟨u,r,rfl⟩ := Finset.mem_image.mp m
    exact P.bound _ r)
  have Y (z) (m : z ∈ F) := Finset.mem_image_of_mem f m
  refine ⟨g ∘ f,fun _ m _ r l => T.mono _ (Y _ m) _ (Y _ r) (P.mono _ m _ r l),
    ?_,?_,fun _ m => T.bound _ (Y _ m),?_⟩
  · intro z m h
    have I := P.fix _ m h
    exact (T.fix _ (Y _ m) (I.trans_lt h)).trans I
  · intro i l m
    exact (lt_irrefl c (L _ m)).elim
  intro n x y e m
  exact T.keep _ _ _ (P.keep _ _ _ e m) (fun _ h => ⟨Y _ (m _ h).1,Y _ (m _ h).2⟩)

/-- A long direct pin cannot be copied through its roof into a lower
source. The copied pin, viewed with a fixed first coordinate d, would
have to be immediate. -/
theorem long_pin_no_lower_copy (M : AnyMotion (o) d a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (P : DirectPin a w c) (K : w < k) (H : k < c)
    (D : PosCopy l b F f) (aF : a ∈ F) (wF : w ∈ F) (kF : k ∈ F) (cF : c ∈ F)
    (df : d < f a) (fa : f a < a) (fw : a ≤ f w) (ft : f w ≤ t) (fc : f c < δ) : False := by
  classical
  have X := P.map D aF wF cF
  have R := X.reach.lower fa.le fw
  have A := (ChainActive.before hreg (.inr M) R df.le).resolve_left df.ne'
  have L := fa.trans_le fw
  have Y := X.motion df L
  have Z : Marked (Response 2 (triple d (f a) (f c)) (triple d (f w) (f c)) E E) (f c) d d :=
    ⟨{d},by simpa using df.trans (L.trans Y.hi),
      fun _ _ T I => (T.pin 0 (by decide) (I (Finset.mem_singleton_self _))).ge⟩
  rcases Rows _ fa (no_step_of_reach R fa) A Y.2 fc (i:=1) (by decide) L.le ft X.reach Z
    with ⟨_,E'⟩|Esc
  · exact L.ne (E' 1 (by decide) le_rfl)
  exact Esc.step.2 (D.mono _ wF _ kF K) (D.mono _ kF _ cF H)

/-- The witnessing row must end at the immediate successor of the
pair. No bound on its original roof relative to t is assumed. -/
theorem interior_roof_exact (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (Q : ReachCofinal a a) (Origins : ∀ z < a, ∃ b, z < b ∧ PinnedFrom d b a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Y : y i ≤ t)
    (AW : a < w) (WY : w ≤ y i) (K : w ⋖ k) (KY : k < y n)
    (P : DirectPin a w k) (Ka : Reach a k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (First : ∀ z, a ≤ z → z < w → ¬Marked (Response n x y E E) (y n) a z) :
    k ⋖ y n ∧ DirectPin a w (y n) ∧ Reach a (y n) ∧ y n ≤ t := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,G⟩ := exists_covBy_of_noMaxOrder a
  obtain ⟨c,H⟩ := exists_covBy_of_noMaxOrder k
  have Copies := interior_adjacent_copies hreg U M Q Origins Rows e V s R Y AW WY K KY P Ka Md Marks Wm First G
  obtain ⟨Long,Ra⟩ := Copies.extend AW K H P.reach
  have da := M.choose_spec.1
  have Ct : c ≤ t := U.base.top.2 (reach_trans (Reach.lower U.base.top.1
    (U.limit.1.trans da).le (AW.le.trans (WY.trans Y))) Ra)
  rcases (le_of_not_gt (H.2 KY)).eq_or_lt with rfl|CY
  · exact ⟨H,Long,Ra,Ct⟩
  exfalso
  obtain ⟨B,BL,BT⟩ := Md
  obtain ⟨J,JL,JT⟩ := Wm
  have N := First a le_rfl AW
  unfold Marked at N
  push Not at N
  let T := {d,a,w,k,c,y i} ∪ (B ∪ J)
  obtain ⟨F,f,D,I,fa⟩ := N T (by
    intro z m
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [da.trans (AW.trans (K.lt.trans KY)),AW.trans (K.lt.trans KY),K.lt.trans KY,
      KY,CY,e.shape.right _ _ s le_rfl,BL _ m,JL _ m])
  have aF : a ∈ F := I (by simp [T])
  have wF : w ∈ F := I (by simp [T])
  have cF : c ∈ F := I (by simp [T])
  have dF : d ∈ F := I (by simp [T])
  have iF : y i ∈ F := I (by simp [T])
  have df := (BT _ _ D (fun _ m => I (by simp [T,m]))).trans_lt (D.mono _ dF _ aF da)
  have fw := JT _ _ D (fun _ m => I (by simp [T,m]))
  have ft : f w ≤ t := by
    have W : f w ≤ f (y i) := WY.eq_or_lt.elim (fun h => (congrArg f h).le)
      (fun h => (D.mono _ wF _ iF h).le)
    exact (W.trans_eq (D.pin _ s.le iF)).trans ((e.shape.le _ s.le).trans Y)
  have Pos : PosCopy (x n) (x 0) F f := ⟨D.mono,D.fix,D.bound,D.keep⟩
  exact long_pin_no_lower_copy hreg M Rows Long K.lt H.lt Pos aF wF (I (by simp [T])) cF
    df fa fw ft ((D.bound _ cF).trans_le (e.shape.le _ le_rfl) |>.trans V)

#print axioms AdjacentCopies.extend
#print axioms long_pin_no_lower_copy
#print axioms interior_roof_exact

end LogicUnity.CrossRepo.JointPinsClosure
