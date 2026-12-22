import LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorMarkerOnly
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitHighInterior
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitInteriorExact DotJointPinsReachLimitSuccessorClip
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a c d q t δ l w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

/-- The high exact interior branch, if it survives, occupies
the last active output w directly under t, with both row roofs
at t's successor. This is not merely a tall-roof approximation. -/
theorem high_exact_interior_uses_terminal_horizon
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Yt : y i ≤ t)
    (High : t < x n) (AW : a < w) (K : w ⋖ k) (P : DirectPin a w k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w) (Exact : ExactDrop a w n x y) :
    l = t ∧ k = t ∧ w ⋖ t ∧ t ⋖ y n ∧ x n = y n := by
  have LY := Lt.trans_lt (High.trans_le (e.shape.le _ le_rfl))
  obtain ⟨LK,C,XY⟩ := exact_interior_beyond_horizon_is_one_step hreg U M Q Top Lt
    Earlier Rows e V s R Yt AW K P LY Md Marks Wm Exact
  have LT : l = t := Lt.antisymm ((C.le_of_lt (High.trans_le (e.shape.le _ le_rfl))))
  exact ⟨LT,LK.symm.trans LT,(LK.symm.trans LT) ▸ K,LT ▸ C,XY⟩

/-- This is a one-point completion criterion for the particular
moving row at the successor roof, not a general completion axiom. -/
def MotionCompletion (d a w l c : Ω) :=
  ∀ ⦃F f p⦄, ({d,a,w,l} : Finset Ω) ⊆ F → PosCopy p d F f →
    f d = d → f l = l → f a < a → f w = a →
    Motion d c a w → Motion d c (f a) a

open DotJointPinsReachLimitTerminalHorizon DotJointPinsReachLimitInteriorMarkerOnly
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitAllOriginFloor

include hreg in
theorem terminal_horizon_exact_drop_supplies_motion
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Yt : y i ≤ t)
    (AW : a < w) (K : w ⋖ l) (P : DirectPin a w l) (C : l ⋖ y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w) (Exact : ExactDrop a w n x y) :
    Motion d (y n) a w := by
  classical
  have da := M.choose_spec.1
  have W := K.lt.trans C.lt
  have Lower (F : Finset Ω) (LF : ∀ z ∈ F, z ≤ l) :=
    normalized_lowering_at_exact_interior hreg U M Q Top Lt Earlier Rows e V s R Yt
      AW.le K.le C.lt Md Marks Wm Exact F LF
  have Move : Motion d (y n) a w := by
    refine ⟨AW,unfold_E.mpr ⟨trip_shape da AW.le W,?_⟩⟩
    intro F LF
    let G := insert l F
    have S : F ⊆ G := Finset.subset_insert _ _
    have lg : l ∈ G := Finset.mem_insert_self _ _
    obtain ⟨f,P,Fd,_,Fw,Fl⟩ := Lower G (by
      intro z m
      exact (Finset.mem_insert.mp m).elim Eq.le (fun H => C.le_of_lt (LF _ H)))
    refine ⟨f,fun _ m _ p => P.mono _ (S m) _ (S p),fun _ m => P.fix _ (S m),?_,?_,?_⟩
    · intro j s m
      interval_cases j
      exacts [Fd,Fw,(lt_irrefl _ (LF _ m)).elim]
    · intro z m
      rcases (C.le_of_lt (LF _ m)).eq_or_lt with E|E
      · exact ((congrArg f E).trans Fl).trans_lt C.lt
      exact ((P.mono _ (S m) _ lg E).trans_eq Fl).trans C.lt
    intro n x y E On
    exact P.keep _ _ _ E (fun j m => ⟨S (On _ m).1,S (On _ m).2⟩)
  exact Move


include hreg in
/-- A high interior source cannot have an exact lowering
branch at all. Clipping forces the terminal horizon to be t;
the resulting actual high motion then starts at an active
quiet ceiling already reaching t, contradicting minimality. -/
theorem no_exact_drop_at_high_interior
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Yt : y i ≤ t)
    (High : t < x n) (AW : a < w) (K : w ⋖ k) (P : DirectPin a w k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w) :
    ¬ExactDrop a w n x y := by
  intro Exact
  obtain ⟨LT,KT,WT,C,XY⟩ := high_exact_interior_uses_terminal_horizon hreg U M Q Top Lt Earlier
    Rows e V s R Yt High AW K P Md Marks Wm Exact
  have KL := KT.trans LT.symm
  have Move := terminal_horizon_exact_drop_supplies_motion hreg U M Q Top Lt Earlier Rows
    e V s R Yt AW (KL ▸ K) (KL ▸ P) (LT.symm ▸ C) Md Marks Wm Exact
  have At := (reach_le Top.1).trans Lt
  have Rt : Reach a t := LT ▸ Top.1
  have Yhigh := High.trans_eq XY
  have Low := U.limit.1.trans M.choose_spec.1
  exact (lt_irrefl a) (U.minimal.above_quiet hreg U.base Move.2 Yhigh V
    (i:=1) (by decide) Low AW WT.le (U.quiet_at hreg M.choose_spec At) Rt)

include hreg in
/-- The high interior failure has no actual disagreement
through the source. Its remaining content is solely the
unmarked source on a row whose positive shape is already right. -/
theorem high_interior_agrees_through_source
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Yt : y i ≤ t)
    (High : t < x n) (AW : a < w) (K : w ⋖ k) (P : DirectPin a w k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (First : ∀ z, a ≤ z → z < w → ¬Marked (Response n x y E E) (y n) a z) :
    ∀ m ≤ n, x m ≤ a → x m = y m := by
  have No := First _ le_rfl AW
  have NX := no_exact_drop_at_high_interior hreg U M Q Top Lt Earlier Rows
    e V s R Yt High AW K P Md Marks Wm
  have AJ : SourceRowsBefore (o) d a t δ := fun _ g A R => Rows _ g (no_step_of_reach R g) A
  have Agree := (all_origin_floor hreg Q U M AJ e V s R Yt Md Marks).2
  intro m H A
  rcases A.eq_or_lt with eq|lt
  · rcases H.eq_or_lt with rfl|H
    · exact ((reach_le (show Reach a l from Top.1)).trans Lt).not_gt (High.trans_eq eq) |>.elim
    have W := root_movement_identifies_first_mark e H eq (eq.symm.le.trans (e.shape.le _ H.le)) AW Wm First
    exact (NX (exact_drop_from_literal_output e H eq W No)).elim
  exact Agree _ H lt

#print axioms terminal_horizon_exact_drop_supplies_motion
#print axioms no_exact_drop_at_high_interior
#print axioms high_interior_agrees_through_source
end LogicUnity.CrossRepo.DotJointPinsReachLimitHighInterior
