import LogicUnity.CrossRepo.JointPinsClosureLocalClose

/-!
# Geometry and immobility below the first long motion

We use the local form of Dot’s MovingWindow argument. The flat-roof
step uses only j < κ. The other rows quantified over by the source
rule have roofs strictly below κ by definition.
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
variable {a b c d p q t : Ω} {n : ℕ} {m s : Ω} {x y z : ℕ → Ω}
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
open DotJointPinsReachLimitOriginStopGeometry DotJointPinsReachLimitCapObstruction
  DotJointPinsReachLimitGeometryStopFrontier DotJointPinsReachLimitHeight
  DotJointPinsReachLimitParentHorizonTest DotJointPinsReachLimitLocalFixedStamp
  DotJointPinsReachLimitHighTopRespond DotJointPinsReachLimitRemoteHorizonCore

section

variable (D : MovingWindow (botElem hreg) d p j t κ)
  (U : QuietObstruction q d t δ) (Cap : κ ≤ δ)

include hreg D

include U Cap in
theorem local_window_parent_row : SourceRow (o) d p t κ :=
  D.active.elim (fun e => e.symm ▸ (show SourceRow (o) d d t κ from
    fun {_ _ _ _} E V => SourceRow.base U E (V.trans_le Cap)))
    (D.controls.rows _ D.parent.lt (no_step_of_reach D.parent.reach D.parent.lt))

theorem local_window_fixed_or_escape
    {n i : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (V : y n < κ) (H : j ≤ y n) (N : j < y n ∨ ¬Step j) (s : i < n)
    (b : p ≤ x i) (k : x i < j) (R : Reach p (y i)) (Y : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d) (L₀ : SourceMark d p n x y) :
    x i = y i ∨ SourceEscape (o) d j n x y i := by
  classical
  by_cases Eq : x i = y i
  · exact .inl Eq
  by_cases Escape : SourceEscape (o) d j n x y i
  · exact .inr Escape
  exact (D.controls.noMove ⟨e,V,H,N,s,b,k,(e.shape.le _ s.le).lt_of_ne Eq,R,Y,M,L₀,Escape⟩).elim

theorem local_window_agree_or_escape
    {n i : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (V : y n < κ) (s : i < n) (R : Reach j (y i)) (Y : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (L : SourceMark d p n x y) (F : ∀ m ≤ n, x m ≤ p → x m = y m) :
    (SourceMark d j n x y ∧ ∀ m ≤ n, x m ≤ j → x m = y m) ∨
    SourceEscape (o) d j n x y i := by
  classical
  by_cases N : SourceEscape (o) d j n x y i
  · exact .inr N
  have b := (reach_le R).trans_lt (e.shape.right _ _ s le_rfl)
  have K (m) (r : m ≤ i) (w : x m < j) : x m = y m := by
    have h := r.trans s.le
    rcases le_or_gt (x m) p with a|a
    · exact F _ h a
    have y' := r.eq_or_lt.elim (fun z => (congrArg y z).le)
      (fun z => (e.shape.right _ _ z s.le).le)
    have Row := local_window_fixed_or_escape hreg D e V b.le (.inl b) (r.trans_lt s) a.le w
      ((reach_trans D.parent.reach R).lower (a.le.trans (e.shape.le _ h)) y') (y'.trans Y) M L
    refine Row.resolve_right fun X => ?_
    rcases r.eq_or_lt with rfl|rr
    · exact N X
    exact X.step.2 (e.shape.right _ _ rr s.le) (e.shape.right _ _ s le_rfl)
  have Ua := le_of_not_gt fun h => h.not_ge ((reach_le R).trans_eq (K _ le_rfl h).symm)
  have Mk := D.parent.mark e s Ua R L.here
  refine .inl ⟨L.extend hreg D.parent Mk,?_⟩
  intro m r a
  rcases a.eq_or_lt with e'|a
  · exact marked_finite e Mk r (e'.symm ▸ FiniteLayer.base _)
  exact K _ (le_of_not_gt fun h => a.not_ge (Ua.trans (e.shape.left _ _ h r).le)) a

include U Cap in
theorem local_window_row : SourceRow (o) d j t κ := by
  intro n x y i e V s g v R M
  rcases local_window_parent_row hreg D U Cap e V s (D.parent.lt.le.trans g) v (reach_trans D.parent.reach R) M with ⟨L,Q⟩|X
  · exact local_window_agree_or_escape hreg D e V s R v M L Q
  obtain ⟨a,h,T,N⟩ := X.unmarked
  exact Or.inr ⟨X.step,X.active,a,h.trans D.parent.lt.le,T,N⟩

include U Cap in
theorem local_window_flat (Jκ : j < κ) (N : ¬Step j) : FlatRoof p j := by
  intro n x y e X H i s g
  have V := H.trans_lt Jκ
  have h := ((e.shape.right _ _ s le_rfl).trans_eq H).le
  have v := h.trans D.bound
  have M : Marked (Response n x y E E) (y n) d d := by
    by_contra W
    have Y := QuietObstruction.exceptional hreg U e (V.trans_le Cap) s (D.active.low.trans g) v W
    exact N ⟨_,H ▸ U.immediate hreg Y.motion⟩
  obtain ⟨L,Q⟩ := (local_window_parent_row hreg D U Cap e V s g v (D.parent.reach.lower g h) M).resolve_right
    fun Y => N ⟨_,H ▸ Y.step⟩
  intro m r
  rcases r.eq_or_lt with rfl|r
  · exact X.trans H.symm
  rcases le_or_gt (x m) p with z|z
  · exact Q _ r.le z
  have w := (e.shape.right _ _ r le_rfl).trans_eq H
  exact (local_window_fixed_or_escape hreg D e V H.ge (.inr N) r z.le ((e.shape.le _ r.le).trans_lt w)
    (D.parent.reach.lower (z.le.trans (e.shape.le _ r.le)) w.le) (w.le.trans D.bound) M L).resolve_right
    (fun Escape => N ⟨_,H ▸ Escape.step⟩)

include U Cap in
theorem local_window_geometry (Jκ : j < κ) (N : ¬Step j) :
    ∃ l, SourceGeometry (o) d p j t κ l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have L := local_window_flat hreg D U Cap Jκ N
  have W := L.recurrent_of_limit D.parent.lt D.parent.reach N
  have V := U.limit.1.trans_le (D.active.low.trans D.parent.lt.le)
  have Z (z) (R : Reach j z) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 V.le D.bound) R)
  obtain ⟨l,R⟩ := bounded_reach_top Z
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder j
  have b := R.2 ((next_iff H).mpr W)
  have B' := Z _ R.1
  have Y := local_window_row hreg D U Cap
  exact ⟨l,D.parent,N,Y,L,H.lt.trans_le b,R,B'⟩

end

/-- Immediacy of reached active motions gives the entire source geometry
below κ. The induction assumes neither rows nor geometry at κ itself. -/
theorem ImmediateBelow.geometry (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (L : ImmediateBelow (o) d κ) (Cap : κ ≤ t) :
    EarlierSourceGeometry (o) d κ t κ := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro jκ N p D A
    have B := jκ.le.trans Cap
    have Cκ := Cap.trans U.base.bound.le
    have Early : EarlierSourceGeometry (o) d j t κ := fun _ g => ih _ g (g.trans jκ)
    have Rows := L.rows_of_geometry hreg U Cap B Early
    have W : MovingWindow (o) d p j t κ :=
      ⟨D,A,B,Early,Rows,fun {_ _ _ _} H =>
        local_no_actual_move hreg U Cκ A D B J Early Rows H⟩
    exact local_window_geometry hreg W U Cκ jκ N

theorem ImmediateBelow.no_move (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (L : ImmediateBelow (o) d κ) (Cap : κ ≤ t)
    (D : ChainActive (o) d p) (A : ReachParent p j)
    (H : ActualMove (o) d p j t δ n i x y) (V : y n < κ) : False := by
  have jκ := H.roof.trans_lt V
  have B := jκ.le.trans Cap
  have E : EarlierSourceGeometry (o) d j t κ :=
    fun _ h => L.geometry hreg U J Cap _ (h.trans jκ)
  exact local_no_actual_move hreg U (Cap.trans U.base.bound.le) A D B J E
    (L.rows_of_geometry hreg U Cap B E) {H with bound := V}

#print axioms local_window_parent_row
#print axioms local_window_fixed_or_escape
#print axioms local_window_agree_or_escape
#print axioms local_window_row
#print axioms local_window_flat
#print axioms local_window_geometry
#print axioms ImmediateBelow.geometry
#print axioms ImmediateBelow.no_move

end LogicUnity.CrossRepo.JointPinsClosure
