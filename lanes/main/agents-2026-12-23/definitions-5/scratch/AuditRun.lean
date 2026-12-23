import LogicUnity.CrossRepo.RoadCrossRootPlainRunProof
open LogicUnity.CrossRepo.RoadCrossRoot.Plain LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRun LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith
open scoped Ordinal
open Ordinal
#print axioms runResults
/-- A run that can be checked by hand: the stem has rank 1, its run takes one step, and the counter goes from k to k+1. -/
example (k : ℕ) : Run 0 0 (two++[([0,1,2,3,4],2)]) k 1 (k+1) :=
  .down (Q:=two) (by decide +kernel) (by decide +kernel) (.stop (by decide +kernel))
/-- g_1(n) = 2n+1, from the plain relation. -/
example : Fast 1 1 1 3 := by
  have h : ∀ j n, Fast 0 j n (n+j) := fun j => by
    induction j with
    | zero => exact fun n => .none n
    | succ j ih => intro n; have := ih (n+1); rw [show n+1+j = n+(j+1) by omega] at this; exact .zero this
  have := Fast.succ (h 2 1) (.none 3)
  rwa [zero_add] at this
