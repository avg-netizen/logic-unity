import LogicUnity.CrossRepo.BOPathPrimitiveCodes
import LogicUnity.CrossRepo.BOPathPrimitiveHeight

/-!
# Enumerating canonical BO addresses

At every numeric lower bound n, a one-step address supplies a valid
code by n²+n+1. This keeps the next-code search primitive recursive.
All comparisons in this file use ordinary numerical order.
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


open Notation

def cap (n : ℕ) := n*n + n + 1

theorem cap_pr : Primrec cap :=
  nat_add.comp (nat_add.comp (nat_mul.comp Primrec.id Primrec.id) Primrec.id) (const 1)

theorem cap_ok (n : ℕ) : valid (cap n) = true := by
  have h := (Code.atStep n).ok
  rw [Code.atStep_num,number_one] at h
  exact h

theorem bound (n : ℕ) : n ≤ cap n := by unfold cap; omega

theorem available (n : ℕ) : ∃ i, n ≤ i ∧ valid i = true := ⟨_,bound n, cap_ok n⟩

def select (n : ℕ) : ℕ :=
  (List.range (cap n + 1)).findIdx fun i => decide (n ≤ i) && valid i

theorem select_pr : Primrec select :=
  list_findIdx (list_range.comp (Primrec.succ.comp cap_pr))
    (Primrec.and.comp nat_le.decide (valid_pr.comp snd)).to₂

theorem select_eq (n : ℕ) : select n = Nat.find (available n) := by
  have v : Nat.find (available n) < (List.range (cap n + 1)).length := by
    rw [List.length_range]
    exact Nat.lt_succ_of_le (Nat.find_min' _ ⟨bound n,cap_ok n⟩)
  apply (List.findIdx_eq v).mpr
  simp only [List.getElem_range]
  constructor
  · simpa only [Bool.and_eq_true,decide_eq_true_eq] using Nat.find_spec (available n)
  · intro j h
    apply Bool.eq_false_iff.mpr
    intro t
    apply Nat.find_min (available n) h
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using t

theorem select_spec (n : ℕ) : n ≤ select n ∧ valid (select n) = true := by
  rw [select_eq]
  exact Nat.find_spec (available n)

theorem select_min {n j : ℕ} (l : n ≤ j) (v : valid j = true) : select n ≤ j := by
  rw [select_eq]
  exact Nat.find_min' _ ⟨l,v⟩

def address (n : ℕ) := (fun i => select (i + 1))^[n] (select 0)

theorem address_pr : Primrec address :=
  nat_iterate Primrec.id (const (select 0)) (select_pr.comp (Primrec.succ.comp snd)).to₂

theorem address_succ (n : ℕ) : address (n+1) = select (address n + 1) :=
  Function.iterate_succ_apply' _ _ _

theorem address_ok (n : ℕ) : valid (address n) = true := by
  cases n with
  | zero => exact (select_spec 0).2
  | succ n => rw [address_succ]; exact (select_spec _).2

theorem address_strict : StrictMono address := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [address_succ]
  exact (select_spec _).1

theorem address_bounds (n : ℕ) : n ≤ address n ∧ address n ≤ cap n := by
  induction n with
  | zero => exact ⟨Nat.zero_le _,select_min (Nat.zero_le _) (cap_ok 0)⟩
  | succ n ih =>
    rw [address_succ]
    refine ⟨(Nat.succ_le_succ ih.1).trans (select_spec _).1,select_min ?_ (cap_ok _)⟩
    unfold cap at *
    nlinarith


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.cap_ok
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.select_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.select_spec
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.select_min
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.address_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.address_strict
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.address_ok
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.address_bounds
