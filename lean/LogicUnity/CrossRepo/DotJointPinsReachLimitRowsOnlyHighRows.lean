import LogicUnity.CrossRepo.DotJointPinsReachLimitHighRows
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyHighInterior
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyFrontier
import LogicUnity.CrossRepo.DotJointPinsReachLimitHighInterior
import LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepFrontier

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyHighRows
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitHighInterior DotJointPinsReachLimitNonstepFrontier
open DotJointPinsReachLimitHighRows
open DotJointPinsReachLimitRowsOnlyHighInterior
open DotJointPinsReachLimitRowsOnlyFrontier
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a d q t δ : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
/-- Every high comparison at a cofinal active source has the
structural row rule, even if the universal point marker fails.
No incoming-origin count or chart width is fixed. -/
theorem high_cofinal_row_agrees_or_escapes_from_rows
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (Cof : ∀ u < a, ∃ b, u < b ∧ PinnedFrom d b a)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Y : y i ≤ t)
    (High : t < x n)
    (Md : Marked (Response n x y E E) (y n) d d) :
    (∀ m ≤ n, x m ≤ a → x m = y m) ∨ SourceEscape (o) d a n x y i := by
  rcases cofinal_origin_row_or_interior_pin_from_rows hreg Cof Q U M Rows
    e V s Y R Md with ⟨_,Eq⟩|Escape|⟨w,k,A,W,K,L,P,Marks,Wm,First⟩
  · exact .inl Eq
  · exact .inr Escape
  have Room (b) (R : Reach a b) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans M.choose_spec.1).le ((reach_le ‹Reach a (y i)›).trans Y)) R)
  obtain ⟨l,T⟩ := bounded_reach_top Room
  exact .inl (high_interior_agrees_through_source_from_rows hreg U M Q T (Room _ T.1) Rows
    e V s R Y High A K P Md Marks Wm First)

include hreg in
/-- At a strict high movement below the region top, there is
no terminal escape. Such a movement lies strictly above every
earlier cofinal active source reaching its output for which
the previous row data are available. -/
theorem high_move_beyond_reached_cofinal_source_from_rows
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (Cof : ∀ u < a, ∃ b, u < b ∧ PinnedFrom d b a)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Y : y i < t)
    (High : t < x n) (Move : x i < y i)
    (Md : Marked (Response n x y E E) (y n) d d) :
    a < x i := by
  rcases high_cofinal_row_agrees_or_escapes_from_rows hreg U M Q Rows Cof e V s R Y.le High Md
    with H|E
  · exact lt_of_not_ge fun A => Move.ne (H _ s.le A)
  exact (E.step.2 Y (High.trans_le (e.shape.le _ le_rfl))).elim

#print axioms high_cofinal_row_agrees_or_escapes_from_rows
#print axioms high_move_beyond_reached_cofinal_source_from_rows
end LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyHighRows
