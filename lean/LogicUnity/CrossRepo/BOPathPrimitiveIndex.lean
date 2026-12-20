import LogicUnity.CrossRepo.BOPathPrimitiveSelect

/-!
# Primitive recursive conversion both ways

The index of an arbitrary number rounds it up to the next canonical
address. On canonical addresses it inverts the enumeration exactly.
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


open Notation

def index (k : ℕ) := (List.range (k+1)).findIdx fun i => decide (k ≤ address i)

theorem index_pr : Primrec index :=
  list_findIdx (list_range.comp Primrec.succ)
    (nat_le.decide.comp fst (address_pr.comp snd)).to₂

theorem beyond (k : ℕ) : ∃ i, k ≤ address i := ⟨k,(address_bounds k).1⟩

theorem index_eq (k : ℕ) : index k = Nat.find (beyond k) := by
  have v : Nat.find (beyond k) < (List.range (k+1)).length := by
    rw [List.length_range]
    exact Nat.lt_succ_of_le (Nat.find_min' _ (address_bounds k).1)
  apply (List.findIdx_eq v).mpr
  simp only [List.getElem_range]
  exact ⟨decide_eq_true (Nat.find_spec (beyond k)),fun j u =>
    decide_eq_false (Nat.find_min (beyond k) u)⟩

theorem index_le {k n : ℕ} : index k ≤ n ↔ k ≤ address n := by
  rw [index_eq]
  exact ⟨fun h => (Nat.find_spec (beyond k)).trans (address_strict.monotone h),
    fun t => Nat.find_min' (beyond k) t⟩

theorem lower (k : ℕ) : k ≤ address (index k) := index_le.mp le_rfl

theorem index_address (n : ℕ) : index (address n) = n :=
  le_antisymm (index_le.mpr le_rfl) (address_strict.le_iff_le.mp (lower _))

theorem rounded (k : ℕ) : address (index k) = select k := by
  refine le_antisymm ?_ (select_min (lower _) (address_ok _))
  generalize h : index k = n
  cases n with
  | zero => exact select_min (Nat.zero_le _) (select_spec k).2
  | succ n =>
    have l : address n < k := lt_of_not_ge fun t =>
      Nat.not_succ_le_self n (h.symm.trans_le (index_le.mpr t))
    rw [address_succ]
    exact select_min (l.trans_le (select_spec k).1) (select_spec k).2

theorem address_index {k : ℕ} (v : valid k = true) : address (index k) = k :=
  le_antisymm ((rounded _).trans_le (select_min le_rfl v)) (lower k)

def code (i : ℕ) : Code := ⟨address i,address_ok i⟩

theorem code_index (c : Code) : code (index c.num) = c := Code.ext (address_index c.ok)

def codes : ℕ ≃ Code where
  toFun := code
  invFun c := index c.num
  left_inv := index_address
  right_inv := code_index


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.index_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.index_le
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.index_address
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.rounded
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.address_index
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.code_index
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.codes
