import LogicUnity.CrossRepo.DotConeDialogueDirect
import LogicUnity.CrossRepo.RawStablePrefixAccess

/-! The first local-owner control arises in the literal compact run. Cutting
its post-donor forest gives the empty-pending special case; it does not prove
that evaluating the original nonempty pending control commutes with that cut. -/
namespace LogicUnity.CrossRepo.DotConeDialogueOccurrence
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open RawCallOrder RawLiteralReach
open DotConeDialogue (wrap)

def nonempty : DotConeForest.Roots := wrap (.unit .nil (.mark .kf (.copy .nil (.unit .nil .kf))))
def localZero : DotConeForest.Roots := wrap (.unit .nil (.mark .kf (.copy .nil (.unit .nil .nil))))

set_option maxRecDepth 8192 in
theorem entered : moves 2 (DotConeForest.compactRoot 2).rows=some nonempty.rows := by decide

theorem reachable_of_moves {k p q} (h : moves k p=some q) : Reaches p q := by
  induction k generalizing p q with
  | zero =>
    have eq : p=q := Option.some.inj h
    exact eq ▸ .refl p
  | succ k ih =>
    by_cases tag : Raw.case p=.M
    · cases m : M p with
      | none => simp [moves,tag,m] at h
      | some p' =>
        have edge : Reaches p p' := .call ⟨0,by simpa [rawStep,tag] using m⟩
        exact edge.trans (ih (by simpa [moves,tag,m] using h))
    · simp [moves,tag] at h

theorem actual_nonempty : Reaches (BOGainLimit.compact 2) nonempty.rows := by
  rw [←DotConeForest.compactRoot_rows]
  exact reachable_of_moves entered

set_option maxRecDepth 8192 in
theorem localZero_prefix : nonempty.rows.take localZero.rows.length=localZero.rows := by decide

theorem actual_local_zero : Reaches (BOGainLimit.compact 2) localZero.rows := by
  refine actual_nonempty.trans ?_
  have valid_run {p q : Pat} (h : Reaches p q) (v : RawBLPWellFormed.Valid p) : RawBLPWellFormed.Valid q := by
    induction h with
    | refl => exact v
    | tail _ e ih =>
      obtain ⟨i,hi⟩ := e
      exact ih (RawBLPWellFormed.raw_call_valid v hi)
  rw [←localZero_prefix]
  exact RawStablePrefixAccess.complete_prefix_reached (valid_run actual_nonempty (BOGainLimit.compact_valid 2))
    (stable_of_local (by decide))
    (actual_nonempty.ranked ⟨_,BOGainLimit.compact_rank 1⟩) (by decide) (by decide)

#print axioms actual_nonempty
#print axioms actual_local_zero
end LogicUnity.CrossRepo.DotConeDialogueOccurrence

