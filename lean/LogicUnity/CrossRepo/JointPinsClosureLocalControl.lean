import LogicUnity.CrossRepo.JointPinsClosureLocalCofinal

/-!
# Control and quietness for inactive sources with bounded rows

This restricts RootRowGuard and RootRowRegion to the two strict bounds.
The shorter region may use the successor of its last reach, since the
original row extends strictly beyond that last reach.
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

theorem RowGuard.local_unconditional (D : RowGuard d j t κ) (U : QuietObstruction q d t δ)
    (g : d < j) (N : ¬AnyMotion (o) d j)
    (e : E n x y) (V : y n < κ) (V' : y n < δ) (s : i < n) (G : j ≤ y i)
    (Y : y i ≤ t) (R : Reach j (y i)) :
    Marked (Response n x y E E) (y n) j j ∧ ∀ a ≤ n, x a ≤ j → x a = y a := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder j
  apply D e V s G Y R
  by_contra M
  have X := QuietObstruction.exceptional hreg U e V' s (g.le.trans G) Y M
  exact N ⟨_,pull_reach hreg X.motion R g H⟩

theorem RowGuard.local_control (D : RowGuard d j t κ) (U : QuietObstruction q d t δ)
    (g : d < j) (N : ¬AnyMotion (o) d j) (R : Reach j l) (B : l ≤ t) (Lκ : l < κ) :
    RootControl j j l := by
  refine ⟨Or.inl rfl,R,?_⟩
  intro n x y i e _ V s G
  have Y := (e.shape.right _ _ s le_rfl).le.trans V
  exact D.local_unconditional hreg U g N e (V.trans_lt Lκ) ((V.trans B).trans_lt U.base.bound) s G
    (Y.trans B) (R.lower G Y)

variable (U : QuietObstruction q d t δ) (D : RowGuard d j t κ)
include U D hreg

theorem RowGuard.local_region (g : d < j) (N : ¬AnyMotion (o) d j)
    (G : j < l) (R : IsGreatest {z | Reach j z} l) (B : l ≤ t)
    (L : l < c) (Y : c ≤ δ) (Cκ : c ≤ κ) (W : ∀ z < c, ∀ b < z, b ≤ l) : Region j l c := by
  have T : Reach j l := R.1
  have A := D.local_control hreg U g N T B (L.trans_le Cκ)
  have K (n) (x y : ℕ → Ω) (e : E n x y) (v : y n < c)
      (i) (s : i < n) (h : j ≤ y i) : FixThrough j n x y := by
    have H := e.shape.right _ _ s le_rfl
    have Q := W _ v _ H
    obtain ⟨M,Z⟩ := D.local_unconditional hreg U g N e (v.trans_le Cκ) (v.trans_le Y) s h
      (Q.trans B) (T.lower h Q)
    exact A.at_edge e (h.trans_lt H) (W _ v) M Z
  refine ⟨G,L,R,fun _ _ _ e v _ s _ _ => W _ v _ (e.shape.right _ _ s le_rfl),
    fun _ _ _ e v _ s h _ => K _ _ _ e v _ s h,∅,by simp,?_⟩
  intro n x y e v b p h
  exact exterior_of_fix hreg ((botElem_le hreg _).trans_lt g) R e b p h (K _ _ _ e v)

theorem RowGuard.local_quiet (J : LeastObstructionBound δ)
    (g : d < j) (N : ¬AnyMotion (o) d j)
    (R : IsGreatest {z | Reach j z} l) (X : l < t)
    (e : E n x y) (V : y n < κ) (V' : y n < δ) (s : i < n) (b : j ≤ x i) (w : y i ≤ l)
    (h : l < y n) : x i = y i := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
  have M := descend hreg e (reach_refl _) s (e.shape.right _ _ s le_rfl) m
  have Y := b.trans m.le
  obtain ⟨A,L⟩ := D.local_unconditional hreg U g N M.2 V V' (i:=1) (by decide) Y
    (w.trans X.le) (Reach.lower R.1 Y w)
  have u := b.lt_of_ne fun eq => m.ne (L 1 (by decide) eq.ge)
  obtain ⟨r,P⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨c,K⟩ := exists_covBy_of_noMaxOrder r
  have Q := cut_motion M P h b w R A
  have Z := D.local_region hreg U g N ((u.trans m).trans_le w) R X.le (P.lt.trans K.lt)
    (le_of_not_gt (K.2 (U.room X.le P))) (le_of_not_gt (K.2 ((le_of_not_gt (P.2 h)).trans_lt V)))
    (fun _ v _ b => P.le_of_lt (b.trans_le (K.le_of_lt v)))
  exact (finite_end_bound hreg U J).1 _ _ X j ⟨Z,fun F =>
    m.ne (F _ _ _ Q.2 P.lt K.lt 1 (by decide) u (m.le.trans w))⟩

#print axioms RowGuard.local_unconditional
#print axioms RowGuard.local_control
#print axioms RowGuard.local_region
#print axioms RowGuard.local_quiet

end LogicUnity.CrossRepo.JointPinsClosure
