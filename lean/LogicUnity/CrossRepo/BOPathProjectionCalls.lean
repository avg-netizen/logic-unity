import LogicUnity.CrossRepo.BOPathProjectionTicks
import LogicUnity.CrossRepo.BOPathLive

/-!
# The height of literal calls lies between the marked height and the Kleene–Brouwer type

The raw rank itself is also a lower bound on call height. These bounds need no stability assumption.
-/

namespace LogicUnity.CrossRepo.BOPath.Projection
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawNodeProjection RawPointerAccessible RawNumericLeaves
open JointPinsFullDemandReduction (allRankSup)
open Above.Words (pure_bound cap cap_lt)
variable {s t : O}
open Relation

noncomputable def calls (P : Pat) : O := by
  classical
  exact if h : Acc (StepR rawStep) P then h.rank else 0

theorem calls_eq (h : Acc (StepR rawStep) P) : calls P=h.rank := by
  classical
  unfold calls
  rw [dif_pos h]

theorem calls_step (h : Acc (StepR rawStep) P) (e : StepR rawStep Q P) :
    calls Q<calls P := by
  rw [calls_eq h,calls_eq (h.inv e)]
  exact h.rank_lt_of_rel e

theorem calls_le (h : Acc (StepR rawStep) P) (k : ∀ Q, StepR rawStep Q P → calls Q<x) :
    calls P≤x := by
  rw [calls_eq h,h.rank_eq]
  apply Ordinal.iSup_le
  intro Q
  apply Order.succ_le_of_lt
  simpa only [calls_eq (h.inv Q.property)] using k Q Q.property

theorem calls_drop (h : Acc (StepR rawStep) P) (e : TransGen (StepR rawStep) Q P) :
    calls Q<calls P := by
  induction e with
  | single s => exact calls_step h s
  | tail _ s ih => exact (ih (h.inv s)).trans (calls_step h s)

theorem ticks_le_calls (r : HasRankRaw P a) : ticks P≤calls P := by
  have h := hit_accessible r
  induction h generalizing a with
  | intro P f ih =>
    apply ticks_le (.intro _ f)
    intro Q e
    obtain ⟨b,_,t⟩ := rank_below_reaches r (literal_exit e)
    exact (ih Q e t).trans_lt (calls_drop (raw_calls_accessible r) e.strict)

theorem rank_le_calls (r : HasRankRaw P a) : a≤calls P := by
  have h := raw_calls_accessible r
  induction r with
  | zero => exact zero_le
  | @succ P a c r ih =>
    exact Order.add_one_le_of_lt ((ih (raw_calls_accessible r)).trans_lt
      (calls_step h ⟨0,by simp [rawStep,c]⟩))
  | @del P a c r ih =>
    exact (ih (raw_calls_accessible r)).trans
      (calls_step h ⟨0,by simp [rawStep,c]⟩).le
  | @trans P Q a c g r ih =>
    exact (ih (raw_calls_accessible r)).trans (calls_step h ⟨0,by simp [rawStep,c,g]⟩).le
  | @lim P v q c e u ih =>
    apply Ordinal.iSup_le
    intro i
    exact (ih i (raw_calls_accessible (u i))).trans
      (calls_step h ⟨i,by simpa [rawStep,c] using e i⟩).le

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.calls_step
#print axioms LogicUnity.CrossRepo.BOPath.Projection.calls_le
#print axioms LogicUnity.CrossRepo.BOPath.Projection.calls_drop
#print axioms LogicUnity.CrossRepo.BOPath.Projection.ticks_le_calls
#print axioms LogicUnity.CrossRepo.BOPath.Projection.rank_le_calls
