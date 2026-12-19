import LogicUnity.CrossRepo.RealizeDirectSampling
import LogicUnity.CrossRepo.RealizeScheduleBoundary
import LogicUnity.CrossRepo.AppMovingIterationInterface

/-!
# Exact algebraic residual dichotomy for Qi schedules

A strictly increasing schedule either has unbounded excess over the
stage number, or eventually advances by one at every step. In the
second case the residual quotient is exactly the nonpositive integers
and equality in it is equality at the first infinite critical level.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open LogicUnity.TrackA AppDyadicCritical RealizeOrbitSchedule
open RealizeClosedShifts (applyActive system cut)
open AppMovingIterationInterface

namespace Series
variable (C : Series)

def tail (b : ℕ) : Series := ⟨fun i => C.f (b+i),fun _ => C.reg _⟩

def drop (b : ℕ) : C.Sampling (C.tail b) where
  r i := b+i
  inc := fun _ _ h => Nat.add_lt_add_left h _
  block i := by
    change C.f (b+i) = forward C.f (b+i) (b+(i+1)-(b+i))
    rw [show b+(i+1)-(b+i) = 1 by omega,forward,forward,comp_top,add_zero]

theorem range_eq_old : Set.range C.completion = old C.f := by
  ext p
  rw [old,Set.mem_iUnion]
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨i,x,rfl⟩ := C.covered q
    exact ⟨i,x,(C.completion_put i x).symm⟩
  · rintro ⟨i,x,rfl⟩
    exact ⟨_,C.completion_put i x⟩

end Series

variable (S : Scheme)

noncomputable def schedule : Series := ⟨flow S,flow_regular S⟩

theorem fast_iff : (schedule S).ResiduallyFinite ↔ S.Fast :=
  (schedule S).residual_iff.trans (flow_bounded S)

theorem slow_tail (h : ¬ S.Fast) : ∃ b, ∀ i ≥ b, S.d (i+1) = S.d i + 1 := by
  by_contra! z
  apply h
  intro q
  induction q with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ q ih =>
    obtain ⟨i,a⟩ := ih
    obtain ⟨j,l,t⟩ := z i
    have u : j+q ≤ S.d j := by
      clear t
      induction j,l using Nat.le_induction with
      | base => exact a
      | succ j _ ih =>
        have s : S.d j < S.d (j+1) := S.inc (Nat.lt_succ_self _)
        omega
    have s : S.d j < S.d (j+1) := S.inc (Nat.lt_succ_self _)
    exact ⟨j+1,by omega⟩

noncomputable def slow_diagonal {b : ℕ} (v : ∀ i ≥ b, S.d (i+1) = S.d i + 1) :
    ((schedule S).tail b).Diagonal where
  indices i := RealizeDyadicSlots.level (cut (S.step (b+i)))
  crit i := active_at _
  step i := by
    change readActive (S.step (b+(i+1))) =
      app (readActive (S.step (b+i))) (readActive (S.step (b+i)))
    rw [←read_app,←add_assoc]
    apply congrArg readActive
    unfold Scheme.step
    rw [v _ (Nat.le_add_right _ _)]
    exact (uWord_self (system S.H) S.base _).symm

theorem slow_image (h : ¬ S.Fast) : old (flow S) = Set.range neg := by
  obtain ⟨b,v⟩ := slow_tail S h
  exact ((schedule S).range_eq_old.symm.trans ((schedule S).drop b).same_range).trans
    (slow_diagonal S v).residual_image

theorem slow_kernel (h : ¬ S.Fast) :
    ∃ k : (schedule S).Levels, (∀ l, (Set.Iio l).Finite ↔ l < k) ∧
      ∀ p q, (schedule S).completion p = (schedule S).completion q ↔
        (schedule S).cut k p = (schedule S).cut k q := by
  obtain ⟨b,v⟩ := slow_tail S h
  have t := ((schedule S).drop b).sampled_kernel (slow_diagonal S v)
  refine ⟨_,fun l => ?_,t⟩
  rw [←Series.visible,ne_eq,t,Series.cut_unit,Series.cut,Series.compare_labels,not_le]

theorem process_separated (H : Leveled) (D : RealizeQiTrace.Deck) (k : ℕ) :
    (schedule (RealizeQiProcess.process H D k)).ResiduallyFinite :=
  (fast_iff _).mpr (RealizeQiProcess.speed H D k)

end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.fast_iff
#print axioms LogicUnity.CrossRepo.RealizeDirect.slow_image
#print axioms LogicUnity.CrossRepo.RealizeDirect.slow_kernel
#print axioms LogicUnity.CrossRepo.RealizeDirect.process_separated
