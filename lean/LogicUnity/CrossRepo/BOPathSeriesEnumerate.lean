import LogicUnity.CrossRepo.BOPathSeriesRecursive

/-!
# An enumeration without invalid inputs

Numerical enumeration alone is used to choose the address. The
well-order on its indices will use the rank of the named tape.
-/

namespace LogicUnity.CrossRepo.BOPath.Series
open LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach RawRankCutCertificates
open Primrec
open Notation (pathOf number path_number number_path)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j m n k : ℕ} {x y a b : O} {P Q : Pat}
variable {xs ys : List ℕ}

variable {p : ℕ → Pat} {f : ℕ → O}

def takeNext (p : ℕ → Pat) (n : ℕ) :=
  (List.range (baseCode n+1)).findIdx fun i => decide (n ≤ i) && good p i

def select (p : ℕ → Pat) (n : ℕ) := (fun j => takeNext p (j+1))^[n] 0

theorem Chain.next_pr (h : Chain p f) : Primrec (takeNext p) := by
  have e : Primrec baseCode := Primrec₂.natPair.comp Primrec.id (const 0)
  exact list_findIdx (list_range.comp (Primrec.succ.comp e))
    (Primrec.and.comp nat_le.decide (h.good_pr.comp snd)).to₂

theorem Chain.select_pr (h : Chain p f) : Primrec (select p) :=
  nat_iterate Primrec.id (const 0) (h.next_pr.comp (Primrec.succ.comp snd)).to₂

theorem Chain.next_iff (h : Chain p f) (n : ℕ) :
    n ≤ takeNext p n ∧ good p (takeNext p n) = true ∧
      ∀ j, n ≤ j → good p j = true → takeNext p n ≤ j := by
  have q : n ≤ baseCode n ∧ good p (baseCode n) = true :=
    ⟨by rw [baseCode_eq];omega,h.first_ok n⟩
  have e : ∃ i, n ≤ i ∧ good p i = true := ⟨_,q⟩
  have v : Nat.find e < (List.range (baseCode n + 1)).length := by
    rw [List.length_range]
    exact Nat.lt_succ_of_le (Nat.find_min' e q)
  have s : takeNext p n = Nat.find e := by
    apply (List.findIdx_eq v).mpr
    simp only [List.getElem_range]
    constructor
    · simpa only [Bool.and_eq_true,decide_eq_true_eq] using Nat.find_spec e
    intro j l
    apply Bool.eq_false_iff.mpr
    intro t
    apply Nat.find_min e l
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using t
  rw [s]
  exact ⟨(Nat.find_spec e).1,(Nat.find_spec e).2,fun _ u t => Nat.find_min' e ⟨u,t⟩⟩

theorem select_step (p : ℕ → Pat) (n : ℕ) : select p (n+1) = takeNext p (select p n+1) :=
  Function.iterate_succ_apply' _ _ _

theorem Chain.mono (h : Chain p f) : StrictMono (select p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [select_step]
  exact (h.next_iff _).1

theorem Chain.selected (h : Chain p f) (n : ℕ) : good p (select p n) = true := by
  cases n with
  | zero => exact h.first_ok 0
  | succ n => rw [select_step]; exact (h.next_iff _).2.1

theorem Chain.bounds (h : Chain p f) (n : ℕ) : n ≤ select p n ∧ select p n ≤ baseCode n := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    rw [select_step]
    exact ⟨(Nat.succ_le_succ ih.1).trans (h.next_iff _).1,
      (h.next_iff _).2.2 _ (ih.2.trans_lt (baseCode_mono (Nat.lt_succ_self n))) (h.first_ok _)⟩


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.next_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.select_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.next_iff
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.mono
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.selected
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.bounds
