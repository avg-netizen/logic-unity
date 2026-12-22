import LogicUnity.CrossRepo.JointPinsClosureHingeLanding

/-!
# The landing is strictly inside the long pin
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
variable {a b c d p q t : Ω} {n : ℕ} {x y z : ℕ → Ω}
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

theorem SealedInterior.end_inactive (U : QuietObstruction q d t δ)
    (D : SealedInterior d a w k c t) : ¬AnyMotion (o) d c := by
  intro A
  have Q := U.quiet_at hreg A.choose_spec D.bound
  have H := U.limit.1.trans D.low
  have N := D.longPin.motion ((botElem_le hreg _).trans_lt H) D.pinLt
  exact D.pinLt.ne (Q _ _ _ N.2 rfl 1 (by decide) H.le)

variable (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (M : AnyMotion (botElem hreg) d a) (D : SealedInterior d a w k c t)
  (Early : EarlierSourceGeometry (botElem hreg) d a t δ)
  (Rows : ∀ u < a, ¬Step u → AnyMotion (botElem hreg) d u → SourceRow (botElem hreg) d u t δ)
  (e : E n x y) (V : y n < δ) (s : i < n) (g : d ≤ x i) (X : x i ≤ c)
  (m : x i < y i) (C' : c < y n)
  (Md : Marked (Response n x y E E) (y n) d d)

include hreg U J M D Early Rows e V s g X m C' Md


theorem SealedInterior.above :
    a < x i := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have L := D.input hreg U J M Early Rows e V s g X m C' Md
  have N := D.inactive hreg U J M Early Rows e V s g X m C' Md
  by_contra! B
  have h := B.lt_of_ne fun e => N (e.symm ▸ M)
  rcases le_or_gt (y i) c with H|H
  · obtain ⟨z,Z,P⟩ := D.origins _ h
    have A := D.ancestor P
    have Y := P.lt.trans (D.pinLt.trans_le L)
    have R : Reach z (y i) := Reach.lower A.1 Y.le H
    have Q := Rows z P.lt (no_step_of_reach R Y) (P.above hreg M)
    rcases Q e V s Y.le (H.trans D.bound) R Md with G|W
    · exact m.ne (G.2 _ s.le Z.le)
    have E' := H.eq_or_lt.resolve_right fun u => W.step.2 u C'
    exact D.end_inactive hreg U (E' ▸ W.active)
  obtain ⟨r,K⟩ := exists_covBy_of_noMaxOrder c
  have R := (le_of_not_gt (K.2 H)).trans_lt (e.shape.right _ _ s le_rfl)
  exact D.no_stop hreg U J M Early Rows e V s g X m C' Md (D.stop_below hreg U M Early Rows K R g B)

/-- A displacement can always be chosen with its base, the entire
copied configuration and the landing inside (a,w). The new base
reaches both the landing and the copied endpoint. -/
theorem SealedInterior.inside (F : Finset Ω) (L : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      a < f d ∧ f d < x i ∧ Reach (f d) (x i) ∧ f (y i) = x i ∧
      Reach (f d) (f c) ∧ f c < w ∧ ¬AnyMotion (o) d (f d) := by
  classical
  have B := D.above hreg U J M Early Rows e V s g X m C' Md
  have T := D.output hreg U J M Early Rows e V s g X m C' Md
  have W := D.input hreg U J M Early Rows e V s g X m C' Md
  have ac := reach_le D.reach
  let G := {d,a,w,k,c,y i} ∪ F
  have I : F ⊆ G := Finset.subset_union_right
  have dG : d ∈ G := by simp [G]
  have aG : a ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  have cG : c ∈ G := by simp [G]
  obtain ⟨f,P,Q,df,fx,R,Y,_,A⟩ := D.rising hreg U J M Early Rows e V s g X m C' Md G (by
    intro z b
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at b
    rcases b with (rfl|rfl|rfl|rfl|rfl|rfl)|b
    exacts [D.low.trans (ac.trans_lt C'),ac.trans_lt C',D.first.lt.trans (D.second.lt.trans C'),
      D.second.lt.trans C',C',e.shape.right _ _ s le_rfl,L _ b])
  have N : ¬ChainActive (o) d (f d) := by
    intro H
    have qa := U.limit.1.trans (df.trans (Q.mono _ dG _ aG D.low))
    have J' := (D.fixed_pair hreg (D.quiet hreg U M) Q aG wG (by simp [G]) cG
      qa.le ((botElem_le hreg _).trans_lt qa) (A H)).1
    exact T.not_ge (J'.ge.trans ((W.eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun e => (Q.mono _ wG _ (by simp [G]) e).le)).trans_eq Y))
  have RC : Reach (f d) (f c) := Q.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (D.low.le.trans ac) D.bound)
    (fun _ _ => ⟨dG,cG⟩)
  have S' := Q.restrict I
  refine ⟨f,⟨S'.mono,fun _ b => P.fix _ (I b),fun _ h b => P.pin _ h (I b),S'.bound,S'.keep⟩,
    S',?_,fx,R,Y,RC,?_,fun h => N (.inr h)⟩
  · exact lt_of_not_ge fun h => N (ChainActive.before hreg (.inr M) (R.lower h B.le) df.le)
  exact lt_of_not_ge fun h => N (ChainActive.before hreg (.inr (D.pin.active hreg M D.pinLt))
    (RC.lower (fx.trans T).le h) df.le)

#print axioms SealedInterior.end_inactive
#print axioms SealedInterior.above
#print axioms SealedInterior.inside

end LogicUnity.CrossRepo.JointPinsClosure
