import LogicUnity.CrossRepo.JointPinsClosureHingeInnerMove

/-!
# The least unmarked ancestor only needs rows at the tested height

The ambient obstruction in Dot’s RowsOnlyEscape, RowsOnlyLeastCase and
RowsOnlyOriginFloor is redundant. Discharging it makes these arguments
available at arbitrary upper bounds.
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

theorem local_least_unmarked_exception_from_rows
    (M : AnyMotion (o) d a) (Q : ReachCofinal a a) (R : SourceRow (o) d a t δ)
    (Rows : SourceRowsBefore (o) d a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (Y : Reach a (y i)) (B : y i ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d)
    (N : ¬Marked (Response n x y E E) (y n) a a)
    (L : ∀ b, PinnedFrom d b a → Marked (Response n x y E E) (y n) b b) :
    y i ⋖ y n ∧ DirectPin a (y i) (y n) ∧ RootException d a n x y i := by
  classical
  have exit {r} (S : r < n) (Y' : Reach a (y r)) (B' : y r ≤ t) :
      y r ⋖ y n ∧ PinnedFrom d a (y r) := by
    obtain ⟨K,H,b,g,P,X⟩ := (R e V S (reach_le Y') B' Y' Md).resolve_left
      (fun T => N T.1.here)
    rcases g.eq_or_lt with rfl|g
    · exact ⟨K,P⟩
    exact (X (L _ (P.trim hreg g Y'))).elim
  obtain ⟨K,P⟩ := exit s Y B
  have Pin := P.pin.choose_spec.pull (reach_refl _) P.lt K
  have Agree (r) (S : r ≤ n) (H : x r < a) : x r = y r := by
    obtain ⟨w,g,j,T⟩ := Q _ (max_lt M.choose_spec.1 H)
    have dv := (le_max_left _ _).trans_lt g
    have Mw := (ChainActive.before hreg (.inr M) T dv.le).resolve_left dv.ne'
    obtain ⟨_,F⟩ := (Rows j Mw T e V s (j.le.trans (reach_le Y)) B (reach_trans T Y) Md).resolve_right (by
      rintro ⟨_,_,b,bu,P,N⟩
      exact N (L _ (P.trim hreg (bu.trans_lt j) Y)))
    exact F _ S ((le_max_right _ _).trans g.le)
  have floor : a ≤ x i := le_of_not_gt fun h =>
    h.not_ge ((reach_le Y).trans_eq (Agree _ s.le h).symm)
  refine ⟨K,Pin,Pin.motion P.low P.lt,?_,floor,?_⟩
  · apply le_of_not_gt
    intro h
    exact N ⟨{a},by simpa using (reach_le Y).trans_lt K.lt,
      fun _ _ T J => (T.fix _ (J (Finset.mem_singleton_self _)) h).ge⟩
  intro m r mi
  have ms := mi.lt_or_gt.resolve_right fun h =>
    K.2 (e.shape.right _ _ h r.le) (e.shape.right _ _ r le_rfl)
  have mk := e.shape.right _ _ ms s.le
  have yA : y m < a := by
    apply lt_of_not_ge
    intro p
    exact (exit r (Y.lower p mk.le) (mk.le.trans B)).1.2 mk K.lt
  exact ⟨Agree _ r.le ((e.shape.le _ r.le).trans_lt yA),yA⟩

theorem local_split_with_least_ancestor_from_rows
    (M : AnyMotion (o) d j) (R : SourceRow (o) d j t δ)
    (A : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (Y : Reach j (y i)) (B : y i ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d) :
    (SourceMark d j n x y ∧ ∀ m ≤ n, x m ≤ j → x m = y m) ∨
      ∃ a, OriginOrSelf d j a ∧ ReachCofinal a a ∧ y i ⋖ y n ∧
        DirectPin a (y i) (y n) ∧ RootException d a n x y i ∧
        LeastUnmarkedAncestor d j (n,x,y) a := by
  rcases R e V s (reach_le Y) B Y Md with H|X
  · exact .inl H
  obtain ⟨K,Act,b,bj,Pin,Nb⟩ := X
  let S := {a | OriginOrSelf d j a ∧ ¬Marked (Response n x y E E) (y n) a a}
  have NE : S.Nonempty := ⟨b,bj.eq_or_lt.elim (fun e => Or.inl e)
    (fun h => Or.inr (Pin.trim hreg h Y)),Nb⟩
  obtain ⟨a,⟨O,N⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min S NE
  have M' : AnyMotion (o) d a := O.elim (fun a => a.symm ▸ M) (fun P => P.above hreg M)
  have C : Reach a j := O.elim (fun r => r.symm ▸ reach_refl j) (fun P => P.reach)
  have Ay := reach_trans C Y
  have Ra : SourceRow (o) d a t δ := O.elim (fun e => e.symm ▸ R)
    (fun P => A P.lt M' C)
  have Qa : ReachCofinal a a := by
    rcases O with rfl|P
    · have b' : b = a := by
        rcases bj.eq_or_lt with e|e
        · exact e
        exact (Min _ ⟨.inr (Pin.trim hreg e Y),Nb⟩ e).elim
      subst b
      exact Pin.cofinal
    exact P.cofinal
  have Ea : SourceRowsBefore (o) d a t δ := fun _ L M R =>
    A (L.trans_le (reach_le C)) M (reach_trans R C)
  have All (b) (P : PinnedFrom d b a) : Marked (Response n x y E E) (y n) b b := by
    by_contra No
    exact Min _ ⟨.inr (O.elim (fun e => e ▸ P) (fun T => pinned_trans hreg P T)),No⟩ P.lt
  obtain ⟨K,T,H⟩ := local_least_unmarked_exception_from_rows hreg M' Qa Ra Ea e V s Ay B Md N All
  exact .inr ⟨_,O,Qa,K,T,H,O,N,fun b g Z => of_not_not fun H => Min _ ⟨Z,H⟩ g⟩

theorem local_escape_from_first_unmarked_origin_from_rows
    (Act : AnyMotion (o) d j) (Rows : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (H : ∃ a, PinnedFrom d a j ∧ ¬Marked (Response n x y E E) (y n) a a) :
    SourceEscape (o) d j n x y i := by
  classical
  obtain ⟨a,⟨P,N⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {a | PinnedFrom d a j ∧ ¬Marked (Response n x y E E) (y n) a a} H
  have Ma := P.above hreg Act
  obtain ⟨K,Pin,X⟩ := local_least_unmarked_exception_from_rows hreg Ma P.cofinal (Rows P.lt Ma P.reach)
    (fun _ g M R => Rows (g.trans P.lt) M (reach_trans R P.reach)) e V s (reach_trans P.reach R) B M N
    (fun b A => of_not_not fun No => Min _ ⟨pinned_trans hreg A P,No⟩ A.lt)
  exact ⟨K,Pin.active hreg Ma X.motion.1,a,P.lt.le,⟨P.low,X.motion.1,_,Pin⟩,N⟩

#print axioms local_least_unmarked_exception_from_rows
#print axioms local_split_with_least_ancestor_from_rows
#print axioms local_escape_from_first_unmarked_origin_from_rows

end LogicUnity.CrossRepo.JointPinsClosure
