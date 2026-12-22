import LogicUnity.CrossRepo.PointerCoverScript

/-!
# Eliminate one cut by finite recursion
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000

variable [Flow X] {x y z : X}
open Flow
open Act
variable {i j p : ℕ} {ρ σ : ℕ → X}

namespace Script

/-- Process a suffix after creating the first pending cut i.
The zero-count and zero-exponent branches are syntactic Boolean tests. -/
def process (i : ℕ) (x : Script) : Script → Script
  | nil => x
  | say p => if p = i then loop x (say 0) else seq x (say p)
  | seq s t => process i (process i x s) t
  | loop s a =>
    if a.live then
      let b := select i true s
      let c := select i false s
      if b.live then loop (seq x c) (loop b a) else seq x (loop c a)
    else process i x s

theorem process_eval (i : ℕ) (ρ : ℕ → X) (t x : Script) :
    eval ρ (process i x t) = run (eval (liftAt i ρ) t) (eval ρ x) := by
  induction t generalizing x with
  | nil => rfl
  | say p =>
    by_cases h : p=i <;> simp only [process,h,if_true,if_false,eval,liftAt] <;> rfl
  | seq s t h k => rw [process,k,h,eval,next]
  | loop s a h _ =>
    have m := measured s i ρ
    rw [process,eval]
    cases q : live a with
    | false => simp only [Bool.false_eq_true,if_false,(dead _).mp q,up_zero,h]
    | true =>
      simp only [if_true]
      cases b : live (select i true s) with
      | false =>
        simp only [Bool.false_eq_true,if_false,eval,up,m.plain ((dead _).mp b),push_rep]
      | true =>
        simp only [if_true,eval,size]
        exact (m.exact (pos b) (isSuccLimit_opow_left isSuccLimit_omega0 (pos q).ne') _).symm

theorem pushes (ρ : ℕ → X) (t : Script) :
    eval (fun p => push (ρ p)) t = push (eval ρ t) := by
  induction t with
  | nil => exact Act.ext fun x => (finish x).symm
  | say p => rfl
  | seq s t h k =>
    rw [eval,h,k,eval]
    exact Act.ext fun x => assoc x _ _
  | loop s a h _ =>
    rw [eval,h,eval]
    exact Act.ext fun x => push_rep _ _ _

/-- Slots are numbered from i. All references earlier than i
are interpreted in the supplied exterior environment. -/
def read (i : ℕ) : List ℕ → Script
  | [] => nil
  | p :: t => process i (say p) (read (i+1) t)

def out (ρ : ℕ → X) (i : ℕ) (w : List ℕ) := eval ρ (read i w)

@[simp] theorem out_nil (ρ : ℕ → X) (i : ℕ) : out ρ i [] = e := rfl

theorem out_cons (ρ : ℕ → X) (i p : ℕ) (w : List ℕ) :
    out ρ i (p::w) = run (out (liftAt i ρ) (i+1) w) (ρ p) :=
  process_eval _ _ _ _

theorem out_push (ρ : ℕ → X) (i : ℕ) (w : List ℕ) :
    out (fun p => push (ρ p)) i w = push (out ρ i w) :=
  pushes _ _

end Script

#print axioms Script.process_eval
#print axioms Script.out_cons
#print axioms Script.out_push

end
end LogicUnity.CrossRepo.PointerCover.Stack
