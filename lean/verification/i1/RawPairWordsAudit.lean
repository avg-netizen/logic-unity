import LogicUnity.CrossRepo.RawAffineTransient
import LogicUnity.CrossRepo.RawPairWords
import LogicUnity.CrossRepo.RawPairEncoding
import LogicUnity.CrossRepo.RawShortRanked

/-! Statement pins and literal controls for A-R723–732. -/

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.RawMacroLeaves
open LogicUnity.CrossRepo.RawAffineTransient

example : (∀ P,Valid P→Ranked P) ↔
    ∀ P,Valid P→Stable P→Raw.case P=.M→¬ Affine P→Ranked P.dropLast→Ranked P :=
  general_i1_iff_movingClosure

example (fail : ¬ ∀ P,Valid P→Ranked P) :
    ∃ P,Valid P ∧ Stable P ∧ Raw.case P=.M ∧ ¬ Affine P ∧ Ranked P.dropLast ∧ ¬ Ranked P :=
  failure_has_moving_frontier fail

namespace PairControls
open LogicUnity.CrossRepo.RawPairWords

example : ∀ w,Good w→Acc StepR w := good_accessible

example : ∀ n h,Attach n h := attach_all

/-- A pair call: the suffix from 4 is repeated with 3 redirected to 4. -/
example : step [.root,.ptr 3,.pair 3 4] 0=some [.root,.ptr 3,.ptr 4] := by decide

/-- Pairs advance with the copy: ⟨3,4⟩ becomes ⟨4,6⟩. -/
example : step [.root,.ptr 3,.pair 3 4,.pair 3 4] 0=
    some [.root,.ptr 3,.pair 3 4,.ptr 4,.pair 4 6] := by decide

/-- A mention strictly inside the band deletes the terminal. -/
example : step [.root,.root,.ptr 4,.pair 3 5] 0=some [.root,.root,.ptr 4] := by decide

/-- A positive index is not a pair call. -/
example : step [.root,.ptr 3,.pair 3 4] 1=none := by decide

example : ∀ w,LogicUnity.CrossRepo.RawPairEncoding.Allowed w→
    LogicUnity.CrossRepo.RawCallOrder.rawStep (LogicUnity.CrossRepo.RawPairEncoding.encode w) 0=
      (step w 0).map LogicUnity.CrossRepo.RawPairEncoding.encode :=
  fun _ ok=>LogicUnity.CrossRepo.RawPairEncoding.word_move ok 0

example : ∀ w,LogicUnity.CrossRepo.RawPairEncoding.Allowed w→Ranked (LogicUnity.CrossRepo.RawPairEncoding.encode w) :=
  LogicUnity.CrossRepo.RawPairEncoding.pair_patterns_ranked

end PairControls

example : ∀ P : Pat,Valid P→(∀ r∈P,r.1.length≤ 4)→Ranked P :=
  LogicUnity.CrossRepo.RawShortRanked.short_patterns_ranked

example : ∀ P : Pat,Valid P→(∀ r∈P.dropLast,r.1.length≤ 4)→Ranked P :=
  LogicUnity.CrossRepo.RawShortRanked.short_prefix_ranked

#print axioms LogicUnity.CrossRepo.RawShortRanked.short_patterns_ranked
#print axioms LogicUnity.CrossRepo.RawShortRanked.short_prefix_ranked
#print axioms general_i1_iff_movingClosure
#print axioms failure_has_moving_frontier
#print axioms LogicUnity.CrossRepo.RawPairWords.attach_all
#print axioms LogicUnity.CrossRepo.RawPairWords.good_accessible
#print axioms LogicUnity.CrossRepo.RawPairEncoding.pair_patterns_ranked
