import LogicUnity.CrossRepo.DotJointPinsReachLimitTerminalHorizon
import LogicUnity.CrossRepo.DotJointPinsReachLimitImageSpectrum

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorMarkerOnly
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitInteriorExact DotJointPinsReachLimitTerminalHorizon
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitAllOriginFloor
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a d q t δ l w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

theorem root_movement_identifies_first_mark
    (e : E n x y) (s : i < n) (X : x i = a) (Y : a ≤ y i)
    (AW : a < w) (Wm : Marked (Response n x y E E) (y n) a w)
    (First : ∀ z, a ≤ z → z < w → ¬Marked (Response n x y E E) (y n) a z) :
    y i = w := by
  classical
  have W : w ≤ y i := by
    apply le_of_not_gt
    intro H
    exact First _ Y H ⟨{y i},by simpa using e.shape.right _ _ s le_rfl,
      fun _ _ P I => ((P.pin _ s.le (I (Finset.mem_singleton_self _))).trans X).ge⟩
  apply W.antisymm'
  apply le_of_not_gt
  intro H
  obtain ⟨F,L,T⟩ := Wm
  let G := {w,y i} ∪ F
  obtain ⟨f,R⟩ := e.respond G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m
    exacts [H.trans (e.shape.right _ _ s le_rfl),e.shape.right _ _ s le_rfl,L _ m])
  have W := T _ _ R Finset.subset_union_right
  exact W.not_gt ((R.mono _ (by simp [G]) _ (by simp [G]) H).trans_eq
    ((R.pin _ s.le (by simp [G])).trans X))

theorem exact_drop_from_literal_output
    (e : E n x y) (s : i < n) (X : x i = a) (Y : y i = w)
    (No : ¬Marked (Response n x y E E) (y n) a a) : ExactDrop a w n x y := by
  classical
  intro F FL
  let G₀ := insert (y i) F
  have G₀L (z) (m : z ∈ G₀) : z < y n := (Finset.mem_insert.mp m).elim
    (fun E => E.trans_lt (e.shape.right _ _ s le_rfl)) (FL _)
  unfold Marked at No
  push Not at No
  obtain ⟨G,f,R,I,Fa⟩ := No G₀ G₀L
  exact ⟨G,f,R,(Finset.subset_insert _ _).trans I,Fa,
    (congrArg f Y).symm.trans ((R.pin _ s.le (I (Finset.mem_insert_self _ _))).trans X)⟩

include hreg in
/-- For a high first-interior row, any actual disagreement
through a is already the exact-image branch. Outside the
single terminal configuration, the remaining failure can only
be the marker, not disagreement of a coordinate through a. -/
theorem high_interior_is_marker_only_or_terminal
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
    (∀ m ≤ n, x m ≤ a → x m = y m) ∨
      (l = t ∧ k = t ∧ w ⋖ t ∧ t ⋖ y n ∧ x n = y n) := by
  classical
  by_cases No : Marked (Response n x y E E) (y n) a a
  · exact (First _ le_rfl AW No).elim
  have AJ : SourceRowsBefore (o) d a t δ :=
    fun _ g A R => Rows _ g (no_step_of_reach R g) A
  have Agree := (all_origin_floor hreg Q U M AJ e V s R Yt Md Marks).2
  by_cases Case : ∃ m < n, x m = a
  · obtain ⟨m,Hm,Ax⟩ := Case
    have Ay := Ax.symm.le.trans (e.shape.le _ Hm.le)
    have W := root_movement_identifies_first_mark e Hm Ax Ay AW Wm First
    exact .inr (high_exact_interior_uses_terminal_horizon hreg U M Q Top Lt Earlier Rows e V
      s R Yt High AW K P Md Marks Wm (exact_drop_from_literal_output e Hm Ax W No))
  refine .inl ?_
  intro m H A
  rcases A.eq_or_lt with eq|lt
  · rcases H.eq_or_lt with rfl|H
    · exact ((reach_le (show Reach a l from Top.1)).trans Lt).not_gt (High.trans_eq eq) |>.elim
    exact (Case ⟨m,H,eq⟩).elim
  exact Agree _ H lt

#print axioms root_movement_identifies_first_mark
#print axioms exact_drop_from_literal_output
#print axioms high_interior_is_marker_only_or_terminal
end LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorMarkerOnly
