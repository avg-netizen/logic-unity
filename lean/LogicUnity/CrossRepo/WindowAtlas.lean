import LogicUnity.CrossRepo.OneRowCore
import Mathlib.Data.Finset.Sort

/-!
# Finite windows of the signed additive core

At width n include every coordinate of every signed minimal sample
of size at most n. No choice of a preferred minimum for a diagram is
needed. A slot is a natural number in the increasing enumeration.
-/
namespace LogicUnity.CrossRepo.Window
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Classical
noncomputable section
private abbrev O := Ordinal.{0}
variable {R : Rows} {n m : ℕ} {a b : O}

def layer (R : Rows) (n : ℕ) : Set O :=
  {x | ∃ d : SignedDiagram 1 n, ∃ f : Fin n → O, SignedMinimal R 1 true d f ∧ x ∈ Set.range f}

theorem finite_layer (R : Rows) (n : ℕ) : (layer R n).Finite := by
  have eq : layer R n =
      ⋃ d : SignedDiagram 1 n, ⋃ f : {f : Fin n → O | SignedMinimal R 1 true d f}, Set.range f.val := by
    ext x
    simp [layer]
  rw [eq]
  apply Set.finite_iUnion
  intro d
  haveI := (finitely_many_signed_minima R 1 true d).to_subtype
  exact Set.finite_iUnion fun f => Set.finite_range _

def pool (R : Rows) : ℕ → Finset O
  | 0 => (finite_layer R 0).toFinset
  | n+1 => pool R n ∪ (finite_layer R (n+1)).toFinset

theorem mem_pool : a ∈ pool R n ↔ ∃ m ≤ n, a ∈ layer R m := by
  induction n with
  | zero => simp [pool]
  | succ n ih =>
    rw [pool,Finset.mem_union,ih,Set.Finite.mem_toFinset]
    constructor
    · rintro (⟨m,le,h⟩|h)
      · exact ⟨m,Nat.le_succ_of_le le,h⟩
      · exact ⟨_,le_rfl,h⟩
    rintro ⟨m,le,h⟩
    rcases le.eq_or_lt with rfl | lt
    · exact Or.inr h
    · exact Or.inl ⟨m,Nat.le_of_lt_succ lt,h⟩

theorem pool_mono (h : n ≤ m) : pool R n ⊆ pool R m := by
  intro x hx
  obtain ⟨k,le,u⟩ := mem_pool.mp hx
  exact mem_pool.mpr ⟨k,le.trans h,u⟩

theorem pool_cover (hR : presents (· ≤ 1) true R) (x : O) :
    (∃ n, x ∈ pool R n) ↔ x < epsilonIntersectionMin := by
  change _ ↔ x ∈ Set.Iio epsilonIntersectionMin
  rw [← one_row_core hR]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨m,_,w⟩ := mem_pool.mp h
    exact ⟨m,w⟩
  rintro ⟨m,w⟩
  exact ⟨m,mem_pool.mpr ⟨m,le_rfl,w⟩⟩

def read (R : Rows) (n : ℕ) : Fin (pool R n).card ↪o O :=
  (pool R n).orderEmbOfFin rfl

theorem range_read (R : Rows) (n : ℕ) : Set.range (read R n) = (pool R n : Set O) :=
  Finset.range_orderEmbOfFin _ _

def slot (R : Rows) (n : ℕ) (x : O) : ℕ := (pool R n).sort.idxOf x

theorem slot_read (i : Fin (pool R n).card) : slot R n (read R n i) = i.val := by
  let e := (pool R n).orderIsoOfFin rfl
  exact ((pool R n).orderIsoOfFin_symm_apply rfl (e i)).symm.trans
    (congrArg Fin.val (e.symm_apply_apply i))

theorem slot_ok (h : a ∈ pool R n) : slot R n a < (pool R n).card := by
  have u : a ∈ Set.range (read R n) := (range_read R n).symm ▸ h
  obtain ⟨i,rfl⟩ := u
  rw [slot_read]
  exact i.isLt

theorem read_slot (h : a ∈ pool R n) : read R n ⟨slot R n a,slot_ok h⟩ = a := by
  have u : a ∈ Set.range (read R n) := (range_read R n).symm ▸ h
  obtain ⟨i,rfl⟩ := u
  exact congrArg (read R n) (Fin.ext (slot_read i))

theorem slot_lt (ha : a ∈ pool R n) (hb : b ∈ pool R n) :
    slot R n a < slot R n b ↔ a < b := by
  change (⟨_,slot_ok ha⟩ : Fin _) < ⟨_,slot_ok hb⟩ ↔ _
  rw [← (read R n).lt_iff_lt,read_slot ha,read_slot hb]

/-- The only data needed for relocation are inclusions between two
finite ordered sets. Out-of-range addresses are sent to slot zero. -/
def relocate (R : Rows) (n i m : ℕ) : ℕ :=
  if hi : i < (pool R n).card then slot R (n+m) (read R n ⟨i,hi⟩) else 0

theorem relocate_slot (h : a ∈ pool R n) (m : ℕ) :
    relocate R n (slot R n a) m = slot R (n+m) a := by
  rw [relocate,dif_pos (slot_ok h),read_slot h]

theorem relocate_twice (h : a ∈ pool R n) (j k : ℕ) :
    relocate R (n+j) (relocate R n (slot R n a) j) k = relocate R n (slot R n a) (j+k) := by
  rw [relocate_slot h,relocate_slot (pool_mono (Nat.le_add_right _ _) h),relocate_slot h,
    Nat.add_assoc]

end
end LogicUnity.CrossRepo.Window
