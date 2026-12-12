import LogicUnity.CrossRepo.RawTransientClosure

/-! Statement pins and literal controls for A-R713–722. The examples fix
the exact form of the two theorems; the `decide` controls show that the
transient clause is inhabited and that crossed words are covered. -/

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RawMacroLeaves LogicUnity.CrossRepo.RawNodeProjection
open LogicUnity.CrossRepo.RawPointerWords LogicUnity.CrossRepo.RawStableFrontier
open LogicUnity.CrossRepo.RawPointerAccessible LogicUnity.CrossRepo.RawTransientClosure

example : ∀ w,Allowed w→Acc (StepR step) w := pointer_words_accessible

example : ∀ P,Valid P→Pure P→Ranked P := pure_ranked

example : ∀ P,Valid P→Acc BeforeM P := beforeM_accessible

example : (∀ P,Valid P→Ranked P) ↔ NoRecurringM := general_i1_iff_noRecurringM

example : (∀ P,Valid P→Ranked P) ↔
    ∀ P,Valid P→Stable P→Raw.case P=.M→Ranked P.dropLast→Ranked P :=
  general_i1_iff_transientClosure

example (fail : ¬ ∀ P,Valid P→Ranked P) :
    ∃ P,Valid P ∧ Stable P ∧ Raw.case P=.M ∧ Ranked P.dropLast ∧ ¬ Ranked P :=
  failure_has_transient_frontier fail

/-- The concatenation theorem needs no ordinal score: a crossed word. -/
example : Acc (StepR step) [0,0,3,4,0,5,3] :=
  good_accessible _ (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; omega)

/-- Crossed links: slot 5 points to 3 across slot 4, slot 6 points to 4. -/
example : step [0,0,3,4] 0=some [0,0,3,0,3] := by decide

/-- The transient clause is inhabited: one root and a three-entry copy row. -/
example : Raw.case (base++[([0,1,2,3,4],2),([3,4,5],1)])=.M := by decide

/-- An ascending four-entry row, the first shape that moves a reference. -/
example : Raw.case (base++[([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1)])=.M := by decide

#print axioms pointer_words_accessible
#print axioms pure_ranked
#print axioms beforeM_accessible
#print axioms general_i1_iff_noRecurringM
#print axioms concat
#print axioms complete_ranked
#print axioms general_i1_iff_transientClosure
#print axioms failure_has_transient_frontier
