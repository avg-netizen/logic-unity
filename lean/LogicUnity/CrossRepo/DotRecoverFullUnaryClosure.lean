import Mathlib.Order.FixedPoints
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
namespace LogicUnity.CrossRepo.DotRecoverFullUnaryClosure
open Function
variable {α : Type*} [CompleteLinearOrder α]

/-- Least prefixed point of a monotone unary map above a given
lower bound. Top is a legitimate failure sentinel. This allows
transfinite closure; no finite-iteration hypothesis is assumed. -/
noncomputable def close (f : α→α) (a : α) : α :=
  sInf {x | a≤x ∧ f x≤x}

theorem close_ge (f : α→α) (a : α) : a≤close f a :=
  le_sInf (fun _ H=>H.1)

theorem close_le {f : α→α} {a x : α} (A : a≤x) (F : f x≤x) :
    close f a≤x :=
  sInf_le ⟨A,F⟩

theorem close_prefixed {f : α→α} (F : Monotone f) (a : α) :
    f (close f a)≤close f a := by
  apply le_sInf
  intro x X
  exact (F (close_le X.1 X.2)).trans X.2

theorem close_mono {f : α→α} (F : Monotone f) : Monotone (close f) := by
  intro a b H
  exact close_le (H.trans (close_ge f b)) (close_prefixed F b)

theorem close_top (f : α→α) : close f ⊤=⊤ :=
  top_unique (close_ge f ⊤)

theorem close_sup {f : α→α} (F : Monotone f) (a b : α) :
    close f (max a b)=max (close f a) (close f b) := by
  rcases le_total a b with L|L
  · rw [max_eq_right L,max_eq_right (close_mono F L)]
  · rw [max_eq_left L,max_eq_left (close_mono F L)]

/-- For a finite set of incoming lower bounds, a monotone
unary function distributes over their maximum with a constant
bound. No continuity is needed. -/
theorem mono_max_sup_le {ι : Type*} (g : α→α) (G : Monotone g) (b c : α)
    (s : Finset ι) (f : ι→α) :
    g (max b (s.sup f))≤c ↔ g b≤c ∧ ∀ i∈s,g (f i)≤c := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty =>
    simp [Finset.sup_empty]
  | @insert i s N IH =>
    rw [Finset.sup_insert,show (f i⊔s.sup f)=max (f i) (s.sup f) from rfl,←max_assoc,IH]
    have E : g (max b (f i))=max (g b) (g (f i)) := (le_total b (f i)).elim
      (fun L=>by rw [max_eq_right L,max_eq_right (G L)])
      (fun L=>by rw [max_eq_left L,max_eq_left (G L)])
    rw [E,max_le_iff]
    simp [Finset.mem_insert,forall_and,and_assoc,and_left_comm,and_comm]

#print axioms close_prefixed
#print axioms close_mono
#print axioms mono_max_sup_le
end LogicUnity.CrossRepo.DotRecoverFullUnaryClosure
