import LogicUnity.CrossRepo.RawCompleteReduction
import LogicUnity.CrossRepo.RawEarlierCut

/-! An exact remaining counterexample to general I-1:
all patterns are complete, the path grows, and it
takes infinitely many M's or infinitely many returns
to an earlier source on its tail of limit openings. -/
namespace LogicUnity.CrossRepo.RawCompleteObstruction

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawCallOrder RawMacroLeaves
open LogicUnity.CrossRepo.RawCompleteReduction RawStableFrontier RawNoCycles RawEarlierCut
open LogicUnity.CrossRepo.RawInfiniteDichotomy

def Moves (w : ℕ→Pat) : Prop :=
  ∀ n,StepR rawStep (w (n+1)) (w n)

def RepeatedReturns (w : ℕ→Pat) : Prop :=
  (∀ N,∃ n,N≤ n ∧ case (w n)=.M) ∨
  ∃ t : ℕ→ℕ,StrictMono t ∧ LimitRun (w ∘ t) ∧
    ∀ N,∃ n,N≤ n ∧ source (w (t (n+1)))< source (w (t n))

def Remaining : Prop :=
  ∃ w : ℕ→Pat,(∀ n,Valid (w n) ∧ Stable (w n)) ∧ Moves w ∧ Grows w ∧ RepeatedReturns w

theorem failure_iff_remaining :
    (¬ ∀ P,Valid P→Ranked P) ↔ Remaining := by
  constructor
  · intro fail
    have no : ¬ ∀ P,Valid P→Stable P→Ranked P := fun all=>fail (general_i1_iff_complete.mpr all)
    push Not at no
    obtain ⟨P,v,s,bad⟩ := no
    have noAcc : ¬Acc (StepR rawStep) P := fun A=>bad ((ranked_iff_acc v).mpr A)
    obtain ⟨w,start,go⟩ := not_acc_iff_exists_descending_chain.mp noAcc
    have hold (n : ℕ) : Valid (w n) ∧ Stable (w n) := by
      induction n with
      | zero => exact start.symm ▸ ⟨v,s⟩
      | succ n ih =>
        obtain ⟨m,step⟩ := go n
        exact ⟨raw_call_valid ih.1 step,raw_stable ih.1 ih.2 (go n)⟩
    exact ⟨w,hold,go,every_infinite_path_grows w (fun n=>(hold n).1) go,
      earlier_source_or_many_M w (fun n=>(hold n).1) go⟩
  · rintro ⟨w,hold,go,_,_⟩ all
    have v := (hold 0).1
    exact (not_acc_iff_exists_descending_chain.mpr ⟨w,rfl,go⟩)
      ((ranked_iff_acc v).mp (all (w 0) v))

end LogicUnity.CrossRepo.RawCompleteObstruction

#print axioms LogicUnity.CrossRepo.RawCompleteObstruction.failure_iff_remaining
