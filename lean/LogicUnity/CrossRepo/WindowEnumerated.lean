import LogicUnity.CrossRepo.WindowOrderType
import Mathlib.Data.Finset.Sort

/-! Increasing finite windows compiled from a seed and an enumeration of
ordered codes. The finite compiler never minimizes an ordinal diagram. -/
namespace LogicUnity.CrossRepo.Window.Enumerated

open Ordinal
open LogicUnity.CrossRepo.Window.Machine
private abbrev O := Ordinal.{0}

structure Atlas (α : Type*) [LinearOrder α] where
  points : ℕ → Finset α
  nested : Monotone points

variable {α : Type*} [LinearOrder α]

def accumulated (seed : Finset α) (next : ℕ → α) : ℕ → Finset α
  | 0 => seed
  | n+1 => insert (next n) (accumulated seed next n)

theorem accumulated_nested (seed : Finset α) (next : ℕ → α) :
    Monotone (accumulated seed next) :=
  monotone_nat_of_le_succ (fun _ => Finset.subset_insert _ _)

/-- Enumerate codes in any order and allow repeats. The seed fixes the
points available at the starting window. -/
def ofEnumeration (seed : Finset α) (next : ℕ → α) : Atlas α :=
  ⟨accumulated seed next, accumulated_nested seed next⟩

theorem mem_ever (seed : Finset α) (next : ℕ → α) (a : α) :
    (∃ n, a ∈ (ofEnumeration seed next).points n) ↔ a ∈ seed ∨ a ∈ Set.range next := by
  constructor
  · rintro ⟨n,h⟩
    induction n with
    | zero => exact Or.inl h
    | succ n ih =>
      change a ∈ insert (next n) (accumulated seed next n) at h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact Or.inr ⟨n,rfl⟩
      · exact ih h
  · rintro (h | ⟨n,rfl⟩)
    · exact ⟨0,h⟩
    · exact ⟨n+1,Finset.mem_insert_self _ _⟩

namespace Atlas

variable (A : Atlas α)

def size (n : ℕ) : ℕ := (A.points n).card

def read (n : ℕ) : Fin (A.size n) ↪o α := (A.points n).orderEmbOfFin rfl

theorem read_range (n : ℕ) : Set.range (A.read n) = (A.points n : Set α) :=
  Finset.range_orderEmbOfFin _ _

/-- The index of a present code. The membership proof is erased. -/
def slot (n : ℕ) {a : α} (h : a ∈ A.points n) : Fin (A.size n) :=
  ((A.points n).orderIsoOfFin rfl).symm ⟨a,h⟩

@[simp] theorem read_slot (n : ℕ) {a : α} (h : a ∈ A.points n) :
    A.read n (A.slot n h) = a :=
  congrArg Subtype.val (((A.points n).orderIsoOfFin rfl).apply_symm_apply ⟨a,h⟩)

theorem read_mem (n : ℕ) (i : Fin (A.size n)) : A.read n i ∈ A.points n :=
  Finset.orderEmbOfFin_mem _ _ _

theorem slot_val_congr {n m : ℕ} {a b : α} (e : n = m) (f : a = b)
    (h₁ : a ∈ A.points n) (h₂ : b ∈ A.points m) :
    (A.slot n h₁).val = (A.slot m h₂).val := by
  subst m
  subst b
  rfl

/-- Transport a slot by looking up its original code in the wider window. -/
def embed (n m : ℕ) (i : Fin (A.size n)) : Fin (A.size (n+m)) :=
  A.slot (n+m) (A.nested (Nat.le_add_right n m) (A.read_mem n i))

@[simp] theorem read_embed (n m : ℕ) (i : Fin (A.size n)) :
    A.read (n+m) (A.embed n m i) = A.read n i :=
  A.read_slot _ _

theorem embed_strict (n m : ℕ) : StrictMono (A.embed n m) := by
  intro i j h
  apply (A.read (n+m)).lt_iff_lt.mp
  simpa only [read_embed] using (A.read n).strictMono h

def relocate (n i m : ℕ) : ℕ :=
  if h : i < A.size n then (A.embed n m ⟨i,h⟩).val else 0

def machine : Machine := ⟨A.relocate⟩

theorem lift_eq (n m : ℕ) (i : Fin (A.size n)) :
    A.machine.lift n i m = (A.embed n m i).val := by
  simp [machine,relocate,i.isLt]

theorem coherent : A.machine.Coherent A.size where
  valid n i m h := by
    rw [A.lift_eq n m ⟨i,h⟩]
    exact (A.embed n m ⟨i,h⟩).2
  mono n i j m hj lt := by
    rw [A.lift_eq n m (⟨i,lt.trans hj⟩ : Fin (A.size n)),
      A.lift_eq n m (⟨j,hj⟩ : Fin (A.size n))]
    exact A.embed_strict n m lt
  self n i h := by
    rw [A.lift_eq n 0 ⟨i,h⟩]
    exact congrArg Fin.val ((A.read n).injective (A.read_embed n 0 ⟨i,h⟩))
  comp n i m k hi := by
    rw [A.lift_eq n (m+k) ⟨i,hi⟩, A.lift_eq n m ⟨i,hi⟩,
      A.lift_eq (n+m) k (A.embed n m ⟨i,hi⟩)]
    exact A.slot_val_congr (Nat.add_assoc n m k) (A.read_embed n m ⟨i,hi⟩) _ _

/-- A semantic interpretation is not consulted during relocation. -/
noncomputable def labels (val : α ↪o O) (n i : ℕ) : O :=
  if h : i < A.size n then val (A.read n ⟨i,h⟩) else 0

theorem labels_spec (val : α ↪o O) :
    A.machine.Labels A.size (A.labels val) where
  mono n i j hj h := by
    simp only [labels,dif_pos (h.trans hj),dif_pos hj]
    exact val.strictMono ((A.read n).strictMono h)
  agree n i m h := by
    rw [A.lift_eq n m ⟨i,h⟩]
    simp [labels,h,(A.embed n m ⟨i,h⟩).2]

theorem rank_of_cover (val : α ↪o O) (n : ℕ) (i : Fin (A.size n))
    (cover : ∀ b < val (A.read n i), ∃ (w : ℕ) (j : Fin (A.size w)), val (A.read w j) = b) :
    A.machine.Rank (.cut n i) (val (A.read n i)) := by
  let L := A.labels_spec val
  have h : siteLabel (A.labels val) (⟨n,i⟩ : Site A.size) = val (A.read n i) := by
    simp [siteLabel,labels,i.isLt]
  rw [← h]
  refine L.rank_of_local_cover A.coherent ⟨n,i⟩ ?_
  intro b hb
  rw [h] at hb
  obtain ⟨w,j,e⟩ := cover b hb
  exact ⟨⟨w,j⟩,by simpa [siteLabel,labels,j.isLt] using e⟩

/-- A covering enumeration need not list its codes in increasing order,
and cannot fail to witness a given smaller value after some stage. -/
theorem rank_of_enum_cover (seed : Finset α) (next : ℕ → α) (val : α ↪o O)
    {n : ℕ} (i : Fin ((ofEnumeration seed next).size n))
    (cover : ∀ b < val ((ofEnumeration seed next).read n i),
      ∃ a, (a ∈ seed ∨ a ∈ Set.range next) ∧ val a = b) :
    (ofEnumeration seed next).machine.Rank (.cut n i) (val ((ofEnumeration seed next).read n i)) := by
  let A := ofEnumeration seed next
  apply A.rank_of_cover
  intro b hb
  obtain ⟨a,occ,e⟩ := cover b hb
  obtain ⟨w,hw⟩ := (mem_ever seed next a).2 occ
  exact ⟨w,A.slot w hw,by simpa using e⟩

end Atlas
end LogicUnity.CrossRepo.Window.Enumerated
