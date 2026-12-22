import LogicUnity.CrossRepo.DotJointPinsReachLimitTopTwoPin
import LogicUnity.CrossRepo.DotJointPinsReachLimitLowForcedRise

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorHorizonSplit
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitCoreReduction DotJointPinsReachLimitRowsOnlyInteriorTop
open DotJointPinsReachLimitLowRoofSeam DotJointPinsReachLimitInteriorExact
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a d q t δ l w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
/-- The reach horizon cannot separate the two roofs of a
first interior failure. If the right roof is beyond the
horizon, a lowering response must fix the horizon, hence
the left roof is beyond it as well. No exact image is assumed. -/
theorem first_interior_roof_cannot_straddle_own_horizon
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (Y : y i ≤ t) (AW : a < w) (WY : w ≤ y i)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (No : ¬Marked (Response n x y E E) (y n) a a) :
    y n ≤ l ∨ l < x n := by
  classical
  rcases le_or_gt (y n) l with L|L
  · exact .inl L
  right
  obtain ⟨G,GL',GT⟩ := lowering_cofinal_root_fixes_horizon_from_rows hreg U M Q Top Lt Rows
    e V s R Y L AW.le (WY.trans (Top.2 R)) Md Wm Marks
  unfold Marked at No
  push Not at No
  obtain ⟨F,f,Resp,I,Fa⟩ := No (insert l G) (by
    intro z m
    exact (Finset.mem_insert.mp m).elim (fun E => E.trans_lt L) (GL' _))
  have Fl := GT _ _ Resp (Finset.subset_insert _ _ |>.trans I) Fa
  exact Fl.symm.trans_lt (Resp.bound _ (I (Finset.mem_insert_self _ _)))

include hreg in
/-- If an exact low failure is inside its own reach horizon,
the right roof is capped at a genuine return from a parent
no later than the first output. No point strictly after the
outgoing successor reaches the roof. -/
theorem exact_low_roof_inside_horizon_has_earlier_reach_parent
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i))
    (Y : y i ≤ t) (XL : x n ≤ t) (AW : a < w) (WY : w ≤ y i)
    (K : w ⋖ k) (KY : k < y n) (P : DirectPin a w k) (YL : y n ≤ l)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Ex : ExactDrop a w n x y) :
    ∃ r, a ≤ r ∧ r ≤ w ∧ ReachParent r (y n) := by
  have ⟨_,Clear⟩ := low_exact_roof_has_no_future_reach hreg U M Q Rows e V s R Y XL AW WY K KY P Md Marks Ex
  have AY := AW.trans (K.lt.trans KY)
  have ReachY : Reach a (y n) := (show Reach a l from Top.1).lower AY.le YL
  have N : ¬ReachCofinal (y n) (y n) := by
    intro Cof
    obtain ⟨b,KB,BY,R⟩ := Cof _ KY
    exact Clear _ KB BY R
  obtain ⟨r,AR,P⟩ := reach_parent_of_gap hreg ReachY AY N
  have RK := le_of_not_gt fun L => Clear _ L P.lt P.reach
  refine ⟨r,AR,K.le_of_lt (RK.lt_of_ne ?_),P⟩
  intro Eq
  exact no_step_of_reach P.reach P.lt ⟨w,Eq.symm ▸ K⟩

#print axioms first_interior_roof_cannot_straddle_own_horizon
#print axioms exact_low_roof_inside_horizon_has_earlier_reach_parent
end LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorHorizonSplit
