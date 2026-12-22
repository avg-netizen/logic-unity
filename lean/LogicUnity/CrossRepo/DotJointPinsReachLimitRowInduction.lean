import LogicUnity.CrossRepo.DotJointPinsReachLimitPlainRows

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRowInduction
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitWindow DotJointPinsReachLimitPlainTail DotJointPinsReachLimitPlainRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ v p : Ω}

/-- Once the pinned cofinal cases have rows, all remaining rows follow
without any ClearLimits assumption. For a plain limit the induction
normalizes through the row at the actual landing point of each response. -/
theorem source_rows_from_pinned_cofinal (U : QuietObstruction q d t δ)
    (B : j ≤ t) (E : EarlierSourceTests (o) d j t δ)
    (P : ∀ a < j, AnyMotion (o) d a → ReachCofinal a a → IncomingPin d a →
      SourceRow (o) d a t δ) :
    ∀ a < j, ¬Step a → ChainActive (o) d a → SourceRow (o) d a t δ := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro L N M
    rcases M with rfl|M
    · exact SourceRow.base U
    by_cases Q : ReachCofinal a a
    · by_cases I : IncomingPin d a
      · exact P _ L M Q I
      have T := plain_tail_without_unique_sources hreg U (L.le.trans B) M Q I
        (fun _ h => E _ (h.trans L))
      have R : SourceRowsBefore (o) d a t δ := by
        intro w W A X
        exact ih _ W (W.trans L) (no_step_of_reach X W) (.inr A)
      exact source_row_from_plain_tail hreg U T R M
    have da := M.choose_spec.1
    obtain ⟨r,H,A⟩ := reach_parent_of_gap hreg
      ((U.limit.reach hreg U.lt.le).2.lower da.le (L.le.trans B)) da Q
    obtain ⟨l,T⟩ := E _ L N _ (ChainActive.before hreg (.inr M) A.reach H) A
    exact T.row

/-- A missing row at the parent of the first bad window can only come
from a pinned cofinal start itself, not from plain limit restoration
or from a child for which the earlier record already exists. -/
theorem parent_row_from_pinned_cofinal (U : QuietObstruction q d t δ)
    (B : j ≤ t) (E : EarlierSourceTests (o) d j t δ) (A : ReachParent p j)
    (M : ChainActive (o) d p)
    (P : ∀ a < j, AnyMotion (o) d a → ReachCofinal a a → IncomingPin d a →
      SourceRow (o) d a t δ) : SourceRow (o) d p t δ :=
  source_rows_from_pinned_cofinal hreg U B E P _ A.lt (no_step_of_reach A.reach A.lt) M

#print axioms source_rows_from_pinned_cofinal
#print axioms parent_row_from_pinned_cofinal

end LogicUnity.CrossRepo.DotJointPinsReachLimitRowInduction

