import LogicUnity.CrossRepo.SubtlePlainCalls
import LogicUnity.CrossRepo.RankLowerBounds

/-! A lower bound for the plain calls.

A-R1233 gets termination of `PlainStep` (raw calls without genuine completion) on every
valid pattern from n-ineffable cardinals.  Forest patterns only make successor and limit
calls, never `M`, so all of their calls are plain (`plain_of_forest`).  Hence termination
of plain calls already gives accessibility of every forest pattern and, through A-R992's
maps, well-foundedness of the ε₀ notation (`wo_onote_of_plain`).  Read over RCA₀ (A-R992,
[paper]): ACA₀ does not prove that plain calls terminate.  Same caveat as A-R992: inside
Lean `ONote` is well-founded anyway; the content is the route through the call tree. -/

namespace LogicUnity.CrossRepo.SubtleReflection

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder RawMacroLeaves
open LogicUnity.CrossRepo.RankLowerBounds

theorem forest_case_ne_M (x : F) : Raw.case (pat x) ≠ .M := by
  cases x with
  | nil => simp [case_pat_nil]
  | snoc i c =>
    by_cases hc : c = .nil
    · subst hc; simp [case_pat_leaf]
    · simp [case_pat_limit i c hc]

/-- Every call of a forest pattern is plain. -/
theorem plain_of_forest {x : F} {Q : Pat} (h : StepR rawStep Q (pat x)) : PlainStep Q (pat x) :=
  ⟨h, fun hM => absurd hM (forest_case_ne_M x)⟩

theorem acc_of_plain_forest (x : F) (h : Acc PlainStep (pat x)) : Acc (StepR rawStep) (pat x) := by
  suffices H : ∀ P, Acc PlainStep P → ∀ x : F, P = pat x → Acc (StepR rawStep) P from
    H _ h x rfl
  intro P hP
  induction hP with
  | intro P _ ih =>
    rintro x rfl
    refine .intro _ fun Q hQ => ?_
    obtain ⟨j, hj⟩ := hQ
    obtain ⟨y, rfl, -⟩ := forest_down x j Q hj
    exact ih _ (plain_of_forest ⟨j, hj⟩) y rfl

/-- **Termination of plain calls gives WO(ε₀)** (as well-foundedness of `ONote`). -/
theorem wo_onote_of_plain (h : ∀ P : Pat, Valid P → Acc PlainStep P) :
    WellFounded (· < · : ONote → ONote → Prop) :=
  wo_onote_of_forests_ranked fun x => acc_of_plain_forest x (h _ (valid_pat x))

/-- The A-R992 witness of the small Veblen stage starts with a genuine completion, so its
lower bound does not pass to plain calls as it stands. -/
theorem svo_stage_genuine :
    Raw.case (LogicUnity.Lanes.AstraA7.Floor.bare 2) = .M ∧
      M (LogicUnity.Lanes.AstraA7.Floor.bare 2) ≠
        copied (LogicUnity.Lanes.AstraA7.Floor.bare 2) := by
  decide +kernel

/-- The A-R992 witness of rank `L(1)` makes a genuine completion at its first call. -/
theorem long_witness_genuine :
    (rawStep (LogicUnity.CrossRepo.BOGainMultiplication.part 1 5) 0).any
      (fun Q => decide (Raw.case Q = .M) && decide (M Q ≠ copied Q)) = true := by
  decide +kernel

end LogicUnity.CrossRepo.SubtleReflection

#print axioms LogicUnity.CrossRepo.SubtleReflection.plain_of_forest
#print axioms LogicUnity.CrossRepo.SubtleReflection.acc_of_plain_forest
#print axioms LogicUnity.CrossRepo.SubtleReflection.wo_onote_of_plain
#print axioms LogicUnity.CrossRepo.SubtleReflection.svo_stage_genuine
#print axioms LogicUnity.CrossRepo.SubtleReflection.long_witness_genuine
