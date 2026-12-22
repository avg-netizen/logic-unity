import LogicUnity.CrossRepo.JointPinsClosureHingeHigh

/-!
# No anchored motion crosses the sealed interval at any higher roof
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

/-- Motions fixing d may be clipped to the successor of its
greatest reach, even when their own roof is much higher. -/
theorem clip_above_base (T : IsGreatest {z | Reach d z} t)
    (H : t ⋖ l) (M : Motion d u a v) (B : v ≤ t) (V : t < u) :
    Motion d l a v := by
  classical
  refine ⟨M.1,unfold_E.mpr ⟨trip_shape M.lo M.1.le (B.trans_lt H.lt),?_⟩⟩
  intro F low
  let G := insert d (insert t F)
  have D : d ∈ G := by simp [G]
  have I : t ∈ G := by simp [G]
  have J : F ⊆ G := fun _ h => by simp [G,h]
  obtain ⟨f,P⟩ := M.2.respond G (by
    intro z m
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [(reach_le T.1).trans_lt V,V,(H.le_of_lt (low _ m)).trans_lt V])
  have fd : f d = d := P.pin 0 (by decide) D
  have R : Reach (f d) (f t) := P.keep _ _ _ T.1 (fun _ _ => ⟨D,I⟩)
  rw [fd] at R
  have ft := (T.2 R).trans_lt H.lt
  refine ⟨f,fun _ m _ r => P.mono _ (J m) _ (J r),fun _ m => P.fix _ (J m),
    ?_,?_,fun _ _ _ e m => P.keep _ _ _ e (fun _ h => ⟨J (m _ h).1,J (m _ h).2⟩)⟩
  · intro i g m
    interval_cases i
    exacts [fd,P.pin 1 (by decide) (J m),(lt_irrefl l (low _ m)).elim]
  intro z m
  exact (H.le_of_lt (low _ m)).eq_or_lt.elim (fun h => (congrArg f h).trans_lt ft)
    (fun h => (P.mono _ (J m) _ I h).trans ft)

variable (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (M : AnyMotion (botElem hreg) d a) (D : SealedInterior d a w k c t)
  (Early : EarlierSourceGeometry (botElem hreg) d a t δ)
  (Rows : ∀ u < a, ¬Step u → AnyMotion (botElem hreg) d u → SourceRow (botElem hreg) d u t δ)

include hreg U J M D Early Rows

/-- With the base pinned, there is no restriction on the new roof. -/
theorem SealedInterior.no_over : NoOver d c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro l u v N X CL
  have Y := (D.level hreg U M Rows).blocks (age_motion N) X
  have YT := Y.trans D.bound
  have R := (U.limit.reach hreg U.lt.le).2
  rcases lt_or_ge t l with h|h
  · obtain ⟨b,H⟩ := exists_covBy_of_noMaxOrder t
    have Z : IsGreatest {z | Reach d z} t := ⟨R,fun _ g => U.base.top.2 (reach_trans
      (Reach.lower U.base.top.1 U.limit.1.le U.lt.le) g)⟩
    have P := clip_above_base Z H N YT h
    exact X.not_gt (D.high hreg U J M Early Rows P.2 H.lt (U.room le_rfl H)
      (i:=1) (by decide) P.lo P.1 YT)
  obtain ⟨r,_,Rc,B⟩ := D.entry hreg U J Early Rows
  have RX : r ≤ u := by
    refine le_of_not_gt fun g => ?_
    have Mark := QuietObstruction.anchored hreg U le_rfl N (h.trans_lt U.base.bound) YT
    have A : SourceMark d d 2 (triple d u l) (triple d v l) :=
      ⟨Mark,fun _ P => (P.lt.not_ge P.low.le).elim⟩
    have W := (reach_le Rc).trans_lt CL
    rcases B.fixed_or_escape hreg U J N.2 (h.trans_lt U.base.bound) W.le (.inl W)
        (i:=1) (by decide) N.lo.le g (R.lower (N.lo.trans N.1).le YT) YT Mark A with E'|E'
    · exact N.1.ne E'
    have I := E'.unmarked
    obtain ⟨z,Z',P,_⟩ := I
    have Z : v = c := Y.eq_or_lt.resolve_right fun p => E'.step.2 p CL
    change PinnedFrom d z v at P
    rw [Z] at P
    rcases Z'.eq_or_lt with rfl|g
    · exact B.parent.no_cofinal P.cofinal
    exact B.parent.gap _ P.low g (P.reach.lower g.le (reach_le Rc))
  refine N.1.ne (D.hold hreg (D.quiet hreg U M) U.limit.1 N.2 (i:=1) (by decide)
    (U.limit.1.trans N.lo) X ?_)
  intro F FL
  obtain ⟨A,AL,AT⟩ := D.roof_test hreg U M Rows
  let G := {d,r,c,q,v} ∪ (A ∪ F)
  have dr := B.parent.lt
  have rc := reach_le Rc
  obtain ⟨f,P⟩ := N.2.respond G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [dr.trans (rc.trans_lt CL),rc.trans_lt CL,CL,U.limit.1.trans (dr.trans (rc.trans_lt CL)),
      N.hi,(AL _ m).trans_lt CL,(FL _ m).trans_lt CL])
  have Q : PosCopy l d G f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have rG : r ∈ G := by simp [G]
  have cG : c ∈ G := by simp [G]
  have vG : v ∈ G := by simp [G]
  have fd : f d = d := P.pin 0 (by decide) (show d ∈ G from by simp [G])
  have fy : f v = u := P.pin 1 (by decide) vG
  have df := fd.symm.trans_lt (Q.mono _ (by simp [G]) _ rG dr)
  have fr := (Q.mono _ rG _ vG (RX.trans_lt N.1)).trans_eq fy
  have I : Reach (f r) (f c) := Q.keep _ _ _ Rc (fun _ _ => ⟨rG,cG⟩)
  have fc := le_antisymm (D.test.isolates D.low D.reach df (fr.le.trans X) I)
    (AT _ (fun _ m => by simp [G,m]) _ _ Q fd fd.ge)
  have Q' : PosCopy l q G f := ⟨Q.mono,fun _ m h => Q.fix _ m (h.trans U.limit.1),Q.bound,Q.keep⟩
  have T : insert v F ⊆ G := fun _ m => (Finset.mem_insert.mp m).elim
    (fun h => by simp [G,h]) (fun h => by simp [G,h])
  exact ⟨f,Q'.restrict T,Q.fix _ (by simp [G]) U.limit.1,fy,fc⟩

theorem SealedInterior.fixed (e : E n x y) (V : c < y n)
    (Z : FixThrough d n x y) (s : i < n) (X : x i ≤ c) : x i = y i := by
  rcases le_or_gt (x i) d with g|g
  · exact Z.lock e s g
  exact (e.shape.le _ s.le).eq_or_lt.resolve_right fun h =>
    D.no_over hreg U J M Early Rows _ _ _ (Z.relative_motion e s g h) X V

#print axioms clip_above_base
#print axioms SealedInterior.no_over
#print axioms SealedInterior.fixed

end LogicUnity.CrossRepo.JointPinsClosure
