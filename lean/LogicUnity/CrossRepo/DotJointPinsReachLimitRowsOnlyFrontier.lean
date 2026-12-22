import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyOriginFloor
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyOuterMotion
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyRecover
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyCofinal
import LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepCofinal
import LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepRecover

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyFrontier
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitRows DotJointPinsReachLimitMark DotJointPinsReachLimitPlan
open DotJointPinsReachLimitNonstepOuterMotion DotJointPinsReachLimitAllOriginFloor DotJointPinsReachLimitPlainRows
open DotJointPinsReachLimitNonstepCofinal DotJointPinsReachLimitNonstepRecover DotJointPinsReachLimitOriginOrder
open DotJointPinsReachLimitRowsOnlyOriginFloor
open DotJointPinsReachLimitRowsOnlyOuterMotion
open DotJointPinsReachLimitRowsOnlyRecover
open DotJointPinsReachLimitRowsOnlyCofinal
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ j : Ω} {n i : ℕ} {x y : ℕ → Ω}

/-- There is no bound on the number of incoming origins. A greatest one
suffices for the complete source-row rule at a cofinal root. -/
theorem greatest_origin_source_row_from_rows (Pin : PinnedFrom d b j)
    (Max : ∀ a, PinnedFrom d a j → a ≤ b)
    (Q : ReachCofinal j j) (U : QuietObstruction q d t δ) (Act : AnyMotion (o) d j)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ) :
    SourceRow (o) d j t δ := by
  classical
  have AJ : SourceRowsBefore (o) d j t δ := fun _ L A R => Rows _ L (no_step_of_reach R L) A
  intro n x y i e V s _ B R M
  by_cases Marks : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a
  · rcases greatest_origin_marker_dichotomy_from_rows hreg Pin Max Q Act U Rows e V s R B M Marks with Mk|⟨K,H⟩
    · exact .inl ⟨⟨Mk,Marks⟩,row_of_all_origin_mark hreg Q U Act AJ e V s R B M ⟨Mk,Marks⟩⟩
    by_cases Mk : Marked (Response n x y E E) (y n) j j
    · exact .inl ⟨⟨Mk,Marks⟩,row_of_all_origin_mark hreg Q U Act AJ e V s R B M ⟨Mk,Marks⟩⟩
    have P := recover_outgoing_from_greatest_from_rows hreg Pin Max Q U Act Rows H K B R
    exact .inr ⟨K,P.active hreg Act H.1,j,le_rfl,⟨Pin.low.trans Pin.lt,H.1,_,P⟩,Mk⟩
  push Not at Marks
  exact .inr (escape_from_first_unmarked_origin_from_rows hreg U Act AJ e V s R B M Marks)

/-- In the unbounded-ancestry case, the only remaining possible
counterexample has a genuine *interior* first marked point and a
direct pin there. Terminal first marks already give the full escape. -/
theorem cofinal_origin_row_or_interior_pin_from_rows (C : ∀ a < j, ∃ b, a < b ∧ PinnedFrom d b j)
    (Q : ReachCofinal j j) (U : QuietObstruction q d t δ) (Act : AnyMotion (o) d j)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (B : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d) :
    (SourceMark d j n x y ∧ ∀ m ≤ n, x m ≤ j → x m = y m) ∨
    SourceEscape (o) d j n x y i ∨
    ∃ w k, j < w ∧ w ≤ y i ∧ w ⋖ k ∧ k < y n ∧ DirectPin j w k ∧
      (∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a) ∧
      Marked (Response n x y E E) (y n) j w ∧
      (∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have AJ : SourceRowsBefore (o) d j t δ := fun _ L A R => Rows _ L (no_step_of_reach R L) A
  by_cases Marks : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a
  · have X := (all_origin_floor hreg Q U Act AJ e V s R B M Marks).1
    have Z : Marked (Response n x y E E) (y n) j (y i) :=
      ⟨{y i},by simpa using e.shape.right _ _ s le_rfl,
        fun _ _ H G => X.trans_eq (H.pin _ s.le (G (Finset.mem_singleton_self _))).symm⟩
    obtain ⟨w,⟨l,Y⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
      {w | j ≤ w ∧ Marked (Response n x y E E) (y n) j w} ⟨y i,reach_le R,Z⟩
    have wY : w ≤ y i := le_of_not_gt (K _ ⟨reach_le R,Z⟩)
    rcases l.eq_or_lt with rfl|h
    · exact .inl ⟨⟨Y,Marks⟩,row_of_all_origin_mark hreg Q U Act AJ e V s R B M ⟨Y,Marks⟩⟩
    obtain ⟨k,W⟩ := exists_covBy_of_noMaxOrder w
    have N (z) (g : j ≤ z) (r : z < w) (T : Marked (Response n x y E E) (y n) j z) := K _ ⟨g,T⟩ r
    have P := cofinal_origins_outgoing_from_rows hreg Act C Q U Rows e V s R B h wY W M Marks Y N
    rcases (le_of_not_gt (W.2 (wY.trans_lt (e.shape.right _ _ s le_rfl)))).eq_or_lt with r|r
    · subst k
      have L := wY.eq_or_lt.resolve_right fun z => W.2 z (e.shape.right _ _ s le_rfl)
      have Mk := N _ le_rfl h
      subst w
      exact .inr (.inl ⟨W,P.active hreg Act h,j,le_rfl,⟨Act.choose_spec.1,h,_,P⟩,Mk⟩)
    exact .inr (.inr ⟨w,k,h,wY,W,r,P,Marks,Y,N⟩)
  push Not at Marks
  exact .inr (.inl (escape_from_first_unmarked_origin_from_rows hreg U Act AJ e V s R B M Marks))

#print axioms greatest_origin_source_row_from_rows
#print axioms cofinal_origin_row_or_interior_pin_from_rows
end LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyFrontier
