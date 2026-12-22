import LogicUnity.CrossRepo.RawRelativeClosure

/-! Axioms of the seven general I-1 reductions, read from Unity's existing
compiled files (nothing is built). Run from `logic-unity/lean` with
`lake env lean <this file>`. This checks the compiled files as they are on
disk; it does not check that they are up to date with the sources. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder RawMacroLeaves RawNodeProjection RawPointerWords
open RawPointerAccessible RawTransientClosure RawRelativeClosure

-- the statements, restated; each `example` fails if the statement differs
example : ∀ w, Allowed w → Acc (StepR step) w := pointer_words_accessible
example : (∀ P, Valid P → Ranked P) ↔ NoRecurringM := general_i1_iff_noRecurringM
example : (∀ P, Valid P → Ranked P) ↔ TransientClosure := general_i1_iff_transientClosure
example (fail : ¬ ∀ P, Valid P → Ranked P) :
    ∃ P, Valid P ∧ Stable P ∧ Raw.case P = .M ∧ Ranked P.dropLast ∧ ¬ Ranked P :=
  failure_has_transient_frontier fail
example {K : Pat → Prop} (cl : CallClosed K) (hyp : RelClosure K) :
    ∀ P, K P → Valid P → Stable P → Ranked P := relative_ranked cl hyp
example {P : Pat} (v : Valid P) (s : Stable P)
    (hyp : ∀ X, Under P X → Valid X → Stable X → Raw.case X = .M → Ranked X.dropLast → Ranked X) :
    Ranked P := ranked_of_under v s hyp
example {P : Pat} (v : Valid P) (s : Stable P) (bad : ¬ Ranked P) :
    ∃ X, Under P X ∧ Valid X ∧ Stable X ∧ Raw.case X = .M ∧ Ranked X.dropLast ∧ ¬ Ranked X :=
  frontier_under v s bad
-- the definitions unfold as the note says
example : TransientClosure =
    (∀ P, Valid P → Stable P → Raw.case P = .M → Ranked P.dropLast → Ranked P) := rfl
example (K : Pat → Prop) : RelClosure K =
    (∀ P, K P → Valid P → Stable P → Raw.case P = .M → Ranked P.dropLast → Ranked P) := rfl
example : NoRecurringM =
    (∀ w : ℕ → Pat, (∀ n, Valid (w n) ∧ Stable (w n)) → RawCompleteObstruction.Moves w →
      ¬ (∀ N, ∃ n, N ≤ n ∧ Raw.case (w n) = .M)) := rfl
example (P : Pat) : Ranked P = ∃ α, HasRankRaw P α := rfl
example : Pat = List (List ℕ × ℕ) := rfl

#print axioms pointer_words_accessible
#print axioms general_i1_iff_noRecurringM
#print axioms general_i1_iff_transientClosure
#print axioms failure_has_transient_frontier
#print axioms relative_ranked
#print axioms ranked_of_under
#print axioms frontier_under
