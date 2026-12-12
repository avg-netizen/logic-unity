import LogicUnity.CrossRepo.WindowPartner
import LogicUnity.CrossRepo.WindowOrder

/-! Only adjacent finite relocation lists are needed by the machine.
Reconstruct longer relocations by ordinary list lookup. -/
namespace LogicUnity.CrossRepo.Window
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
variable {R : Rows} {n m : ℕ}

theorem canonical_coherent (R : Rows) :
    (machine R).Coherent (fun n => (pool R n).card) where
  valid n i m hi := by
    have h : read R n ⟨i,hi⟩ ∈ pool R n := Finset.orderEmbOfFin_mem _ _ _
    change relocate R n i m < _
    rw [relocate,dif_pos hi]
    exact slot_ok (pool_mono (Nat.le_add_right _ _) h)
  mono n i j m hj lt := by
    have hi := lt.trans hj
    have h (l : Fin (pool R n).card) : read R n l ∈ pool R (n+m) :=
      pool_mono (Nat.le_add_right _ _) (Finset.orderEmbOfFin_mem _ _ _)
    change relocate R n i m < relocate R n j m
    rw [relocate,relocate,dif_pos hi,dif_pos hj,slot_lt (h _) (h _)]
    exact (read R n).strictMono lt
  self n i hi := by
    change relocate R n i 0 = _
    rw [relocate,dif_pos hi,Nat.add_zero,slot_read]
  comp n i m k hi := by
    have h : read R n ⟨i,hi⟩ ∈ pool R n := Finset.orderEmbOfFin_mem _ _ _
    simpa only [slot_read,machine] using relocate_twice h m k

/-- The canonical inclusion preserves the coordinates, hence both signs
of every row, zero and addition test. -/
theorem chart_restrict (R : Rows) (n m : ℕ) :
    chart R n = signedDiagram R 1 true (fun i : Fin (pool R n).card =>
      read R (n+m) ⟨(machine R).lift n i m,(canonical_coherent R).valid n i m i.isLt⟩) := by
  unfold chart
  congr 1
  funext i
  have h : read R n i ∈ pool R n := Finset.orderEmbOfFin_mem _ _ _
  refine (read_slot (pool_mono (Nat.le_add_right n m) h)).symm.trans ?_
  apply congrArg (read R (n+m))
  apply Fin.ext
  exact (dif_pos i.isLt : relocate R n i m = _).symm

/-- The machine can run with finite lists and no comparison of ordinals.
A malformed index is assigned zero. -/
def hop (T : ℕ → List ℕ) (n i : ℕ) : ℕ → ℕ
  | 0 => if i < (T n).length then i else 0
  | m+1 => match (T n)[i]? with
    | none => 0
    | some j => hop T (n+1) j m

def replay (T : ℕ → List ℕ) : Machine := ⟨hop T⟩

def Machine.adjacent (D : Machine) (size : ℕ → ℕ) (n : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (size n) => D.lift n i.val 1

theorem hop_eq {D : Machine} {size : ℕ → ℕ} (C : D.Coherent size) (n i m : ℕ)
    (hi : i < size n) : hop (D.adjacent size) n i m = D.lift n i m := by
  induction m generalizing n i with
  | zero => simp [hop,Machine.adjacent,hi,C.self _ _ hi]
  | succ m ih =>
    have lookup : (D.adjacent size n)[i]? = some (D.lift n i 1) := by
      rw [List.getElem?_eq_getElem (by simpa [Machine.adjacent])]
      simp [Machine.adjacent]
    rw [hop,lookup]
    exact (ih _ _ (C.valid _ _ 1 hi)).trans
      ((C.comp n i 1 m hi).trans (by rw [Nat.add_comm 1 m]))

noncomputable def lists (R : Rows) : ℕ → List ℕ :=
  (machine R).adjacent (fun n => (pool R n).card)

/-- Extensional equality transfers E, M and every rank derivation. -/
theorem replay_eq (R : Rows) : replay (lists R) = machine R := by
  unfold replay machine
  congr 1
  funext n i m
  by_cases h : i < (pool R n).card
  · exact hop_eq (canonical_coherent R) n i m h
  rw [relocate,dif_neg h]
  cases m with
  | zero => simp [hop,lists,Machine.adjacent,h]
  | succ m =>
    have none : (lists R n)[i]? = none := List.getElem?_eq_none
      (by simpa [lists,Machine.adjacent] using Nat.le_of_not_gt h)
    rw [hop,none]

theorem replay_query (hR : presents (· ≤ 1) true R) (q : Query) :
    ∃ s, compileQuery q q.width (chart R q.width) = some s ∧
      Acc (replay (lists R)).Step s ∧
      ∀ a, (replay (lists R)).Rank s a ↔ a = q.target := by
  rw [replay_eq]
  exact start_rank hR q

end LogicUnity.CrossRepo.Window
