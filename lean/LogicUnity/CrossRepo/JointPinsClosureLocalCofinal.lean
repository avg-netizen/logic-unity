import LogicUnity.CrossRepo.JointPinsClosureLocalOutgoing

/-!
# All active source rows below the first long motion from earlier geometry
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

theorem cofinal_origin_floor (Q : ReachCofinal j j) (U : QuietObstruction q d t δ)
    (Act : AnyMotion (o) d j) (Rows : SourceRowsBefore (o) d j t κ)
    (e : E n x y) (V : y n < κ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (N : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a) :
    j ≤ x i ∧ ∀ m ≤ n, x m < j → x m = y m := by
  have Agree (m) (r : m ≤ n) (L : x m < j) : x m = y m := by
    obtain ⟨v,G,H,Rv,_,_⟩ := compatible_child_cofinal hreg U ((reach_le R).trans B)
      Act Q _ (max_lt L Act.choose_spec.1)
    have dv := (le_max_right _ _).trans_lt G
    have Mv := (ChainActive.before hreg (.inr Act) Rv dv.le).resolve_left dv.ne'
    have Row := Rows H Mv Rv
    obtain ⟨_,A⟩ := (Row e V s (reach_le (reach_trans Rv R)) B (reach_trans Rv R) M).resolve_right (by
      rintro ⟨_,_,a,g,P,No⟩
      exact No (N _ (P.trim hreg (g.trans_lt H) R)))
    exact A m r ((le_max_left _ _).trans G.le)
  exact ⟨le_of_not_gt fun h => h.not_ge ((reach_le R).trans_eq (Agree _ s.le h).symm),Agree⟩

/-- At a cofinal source the earlier rows suffice. In the interior
case the direct pin reaches one step farther, allowing the tight-pair
argument even when the last coordinate of the row does not move. -/
theorem ImmediateBelow.cofinal_row (U : QuietObstruction q d t δ)
    (L : ImmediateBelow (o) d κ) (Cap : κ ≤ t)
    (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ) :
    SourceRow (o) d j t κ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro n x y i e V s _ B R M
  have AJ : SourceRowsBefore (o) d j t κ := fun _ g A R => Rows _ g (no_step_of_reach R g) A
  by_cases Marks : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a
  · obtain ⟨X,Eq⟩ := cofinal_origin_floor hreg Q U Act AJ e V s R B M Marks
    have Z : Marked (Response n x y E E) (y n) j (y i) :=
      ⟨{y i},by simpa using e.shape.right _ _ s le_rfl,
        fun _ _ H G => X.trans_eq (H.pin _ s.le (G (Finset.mem_singleton_self _))).symm⟩
    obtain ⟨w,⟨l,Y⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
      {w | j ≤ w ∧ Marked (Response n x y E E) (y n) j w} ⟨y i,reach_le R,Z⟩
    have wY : w ≤ y i := le_of_not_gt (K _ ⟨reach_le R,Z⟩)
    rcases l.eq_or_lt with rfl|h
    · left
      refine ⟨⟨Y,Marks⟩,?_⟩
      intro m r E
      rcases E.eq_or_lt with g|g
      · exact marked_finite e Y r (g.symm ▸ FiniteLayer.base _)
      exact Eq _ r g
    obtain ⟨k,W⟩ := exists_covBy_of_noMaxOrder w
    have N (z) (g : j ≤ z) (r : z < w) (T : Marked (Response n x y E E) (y n) j z) := K _ ⟨g,T⟩ r
    have P := cofinal_first_mark_pin hreg Q Act U Rows e V (Cap.trans U.base.bound.le)
      s R B h wY W M Marks Y N
    have A := quiet_outgoing_roof_reached hreg U Q Act ((reach_le R).trans B) P h W
    have End := L.first hreg U Act e V (V.le.trans Cap) s R X M h wY Y N W (.inr (.inr A))
    have Step' : w ⋖ y n :=
      ⟨wY.trans_lt (e.shape.right _ _ s le_rfl),fun _ g H => W.2 g (H.trans_le End)⟩
    have W' := wY.eq_or_lt.resolve_right fun g => Step'.2 g (e.shape.right _ _ s le_rfl)
    subst w
    exact .inr ⟨Step',P.active hreg Act h,j,le_rfl,⟨Act.choose_spec.1,h,_,P⟩,N _ le_rfl h⟩
  push Not at Marks
  exact .inr (local_escape_from_first_unmarked_origin_from_rows hreg Act AJ e V s R B M Marks)

theorem ImmediateBelow.rows_of_geometry (U : QuietObstruction q d t δ)
    (L : ImmediateBelow (o) d κ) (Cap : κ ≤ t) (B : j ≤ t)
    (Earlier : EarlierSourceGeometry (o) d j t κ) :
    ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro h N M
    by_cases Q : ReachCofinal a a
    · exact L.cofinal_row hreg U Cap Q M fun _ g => ih _ g (g.trans h)
    have da := M.choose_spec.1
    obtain ⟨u,Y,P⟩ := reach_parent_of_gap hreg
      ((U.limit.reach hreg U.lt.le).2.lower da.le (h.le.trans B)) da Q
    obtain ⟨l,Child⟩ := Earlier _ h N _ (ChainActive.before hreg (.inr M) P.reach Y) P
    exact Child.row

#print axioms cofinal_origin_floor
#print axioms ImmediateBelow.cofinal_row
#print axioms ImmediateBelow.rows_of_geometry

end LogicUnity.CrossRepo.JointPinsClosure
