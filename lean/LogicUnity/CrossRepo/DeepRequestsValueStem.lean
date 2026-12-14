import LogicUnity.CrossRepo.DeepStem

/-! Copy-head stems whose first argument (and count) depend on the evaluation point
(note `I1-DEEP-REQUESTS-VALUE-draft.md`).

In the request grammar the list under a copy head is based at the frame value, and
inside a body the innermost frame value is the evaluation point. A-R994 therefore
specifies the stem of `copy b k` as `fun g s => deepStem (A s) S (V s) g s`, with
`A s = -s + val_s k` (the increment of the children over the base) and `V s` the count of
`b`. This is `pStem`.

What carries over pointwise: raising, monotonicity in the first argument at a point,
and continuity along limits of the first argument at a point (`pStem_raises`,
`pStem_mono`, `pStem_approaches`), plus left-cancellation for `-s + ·`
(`sub_approaches`).

What does not: the copy-leaf rule. The children of a copy head whose list ends in a
childless node are the finite chains `pchain`, in which every inner head is evaluated at
its own point with its own increment `A t`. `deepStem`'s successor clause iterates with a
constant increment. The two agree when `A` and `V` are constant (`pchain_const`,
`approaches_succ_const`); in general they need not (draft, section 3). -/
namespace LogicUnity.CrossRepo.DeepRequestsValue

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3
open LogicUnity.CrossRepo.DeepStem

/-- A copy head with point-dependent increment `A` and count `V`. -/
noncomputable def pStem (A : O → O) (S : Transformer) (V : O → O) : Transformer :=
  fun g s => deepStem (A s) S (V s) g s

/-- The finite chains of copy heads with the same children: each inner head is read at
its own point. -/
noncomputable def pchain (A : O → O) (S : Transformer) (V : O → O) (n : ℕ) : Transformer :=
  (fun X => pStem A X (fun _ => 0))^[n] (pStem A S V)

theorem pchain_zero (A : O → O) (S : Transformer) (V : O → O) :
    pchain A S V 0 = pStem A S V := rfl

theorem pchain_succ (A : O → O) (S : Transformer) (V : O → O) (n : ℕ) :
    pchain A S V (n+1) = pStem A (pchain A S V n) (fun _ => 0) :=
  Function.iterate_succ_apply' ..

theorem pStem_const (a : O) (S : Transformer) (v : O) :
    pStem (fun _ => a) S (fun _ => v) = deepStem a S v := rfl

theorem pchain_const (a : O) (S : Transformer) (v : O) (n : ℕ) :
    pchain (fun _ => a) S (fun _ => v) n = chain a S v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pchain_succ,chain_succ,ih]; rfl

theorem pStem_raises (A : O → O) {S : Transformer} (hS : Raises S) (V : O → O) :
    Raises (pStem A S V) :=
  fun g hg s => deepStem_raises (A s) hS (V s) g hg s

theorem pchain_raises (A : O → O) {S : Transformer} (hS : Raises S) (V : O → O) (n : ℕ) :
    Raises (pchain A S V n) := by
  induction n with
  | zero => exact pStem_raises A hS V
  | succ n ih => rw [pchain_succ]; exact pStem_raises A ih _

/-- Monotone in the first argument at the point of evaluation. -/
theorem pStem_mono {S : Transformer} (hS : Raises S) (V : O → O) {g : Op} (hg : Exp g)
    {A B : O → O} {s : O} (h : A s ≤ B s) : pStem A S V g s ≤ pStem B S V g s :=
  stem_mono hS (V s) hg s (B s) h

theorem pStem_strict {S : Transformer} (hS : Raises S) (V : O → O) {g : Op} (hg : Exp g)
    {A B : O → O} {s : O} (h : A s < B s) : pStem A S V g s < pStem B S V g s :=
  stem_strict hS (V s) hg s h

/-- Continuity along a limit of the first argument, read at one point. -/
theorem pStem_approaches {S : Transformer} (hS : Raises S) (V : O → O) {g : Op} (hg : Exp g)
    (s : O) {A : ℕ → O → O} {B : O → O} (h : Approaches (fun m => A m s) (B s)) :
    Approaches (fun m => pStem (A m) S V g s) (pStem B S V g s) :=
  approaches_limit hS (V s) hg s h

/-- The copy-leaf rule holds for constant increment and count (it is DeepItems'). -/
theorem approaches_succ_const (a : O) {S : Transformer} (hS : Raises S) (v : O) {g : Op}
    (hg : Exp g) (s : O) :
    Approaches (fun m => pchain (fun _ => a) S (fun _ => v) (2^m-1) g s)
      (pStem (fun _ => a+1) S (fun _ => v) g s) := by
  simpa only [pchain_const,pStem_const] using approaches_succ a hS v hg s

/-- Left-cancellation: removing a common base keeps strict convergence. -/
theorem sub_approaches {f : ℕ → O} {a s : O} (hf : ∀ m, s ≤ f m) (h : Approaches f a) :
    Approaches (fun m => f m - s) (a - s) := by
  have ha : s ≤ a := (hf 0).trans (h.1 0).le
  refine ⟨fun m => ?_,?_⟩
  · have e1 := Ordinal.add_sub_cancel_of_le (hf m)
    have e2 := Ordinal.add_sub_cancel_of_le ha
    have lt := h.1 m
    rw [← e1,← e2] at lt
    exact (add_lt_add_iff_left s).1 lt
  · have key : s + ⨆ m, (f (m+1) - s) = a := by
      rw [(isNormal_add_right s).map_iSup Ordinal.bddAbove_of_small]
      simp only [Ordinal.add_sub_cancel_of_le (hf _)]
      exact h.2
    rw [← key,Ordinal.add_sub_cancel]

end LogicUnity.CrossRepo.DeepRequestsValue

#print axioms LogicUnity.CrossRepo.DeepRequestsValue.pStem_approaches
#print axioms LogicUnity.CrossRepo.DeepRequestsValue.sub_approaches
#print axioms LogicUnity.CrossRepo.DeepRequestsValue.approaches_succ_const
