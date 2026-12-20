import LogicUnity.CrossRepo.JointPinsWellorderCertificate

/-!
# Every eligible map has a set certificate

At a limit level, starting anywhere and iterating the singleton operation
gives enough indices to collect all the iterated preservation tests.
Each slice of the family is itself one of the tests.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

variable (ho : IsSuccPrelimit o)

noncomputable def tick (x : Space o) : Space o :=
  ⟨{x.val}, mem_vonNeumann.mpr (by
    rw [rank_singleton]
    exact ho.succ_lt (mem_vonNeumann.mp x.prop))⟩

theorem tick_two (x : Space o) : Two (tick ho x) x x := by
  change ({x.val} : ZFSet) = {x.val, x.val}
  simp

noncomputable def ticks (a : Space o) : ℕ → Space o
  | 0 => a
  | n+1 => tick ho (ticks a n)

theorem ticks_injective (a : Space o) : Function.Injective (ticks ho a) := by
  have m : StrictMono (fun n => (ticks ho a n).val.rank) := by
    apply strictMono_nat_of_lt_succ
    intro n
    apply rank_lt_of_mem
    exact ((two_iff ..).mp (tick_two ho (ticks ho a n)) _).mpr (.inl rfl)
  exact fun _ _ e => m.injective (congrArg (fun x : Space o => x.val.rank) e)

def iterTest (k : Kind) : ℕ → BinaryTest o
  | 0 => derivative (fundamental ho k)
  | n+1 => derivative (iterTest k n)

theorem iter_test (k : Kind) (n : ℕ) : (horizon ho).Test (iterTest ho k n) := by
  induction n with
  | zero =>
    rw [iterTest, derivative_eq ho]
    exact .pass (fundamental_test ho k)
  | succ n h =>
    rw [iterTest, derivative_eq ho]
    exact .pass h

theorem witness (a : Space o) {G : Universe o} {f : Space o → Space o}
    (c : Codes G f) (h : (horizon ho).Logical f) :
    ∃ T, Certificate (hierarchy o) T G := by
  classical
  obtain ⟨m, inj⟩ := Countable.exists_injective_nat (Kind × ℕ)
  let code := ticks ho a ∘ m
  have inv : ∃ d : Space o → Kind × ℕ, Function.LeftInverse d code := by
    letI : Nonempty (Kind × ℕ) := ⟨.point, 0⟩
    exact ⟨_, Function.leftInverse_invFun ((ticks_injective ho a).comp inj)⟩
  obtain ⟨d, hd⟩ := inv
  let F := fun i => iterTest ho (d i).1 (d i).2
  let T := familyCode F
  have e (i) : slice T i = F i := slices ho F i
  have index (k n) : slice T (code (k,n)) = iterTest ho k n := by
    rw [e]
    unfold F
    rw [hd (k,n)]
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [basic_eq ho]
    refine ⟨code (k,0), ?_⟩
    rw [index, iterTest]
    exact fun _ => Iff.rfl
  · intro i
    refine ⟨code ((d i).1, (d i).2+1), ?_⟩
    rw [index, iterTest, e i]
    exact fun _ => Iff.rfl
  · intro k
    rw [basic_eq ho]
    exact (c.relates _).mpr (h (fundamental_test ho k))
  · intro i
    rw [e]
    exact (c.relates _).mpr (h (iter_test ho _ _))

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.ticks_injective
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.iter_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.witness
