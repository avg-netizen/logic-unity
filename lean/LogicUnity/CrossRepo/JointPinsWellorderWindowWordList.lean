import LogicUnity.CrossRepo.JointPinsWellorderWindowWordSorted

/-!
# The explicit binomial list of tests

For a source in interval n and a target in interval m it is
enough to consider the sublists of the descending list below m
having length m minus n. There are exactly m choose n entries,
including no entries for a target in an earlier interval.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


local notation "ceil" => upper z
local notation "back" => inverse z

local notation "PAdd" => Ordinal.IsPrincipal (· + ·)

variable {i l : ℕ} {y : ℕ → Set.Iio o}
variable {F G : ℕ → ℕ → Prop}
local notation "shifted" => Bounds.tail (Bounds.actions A z)

variable {W : Ultrafilter (ℕ × ℕ)}
local notation "Edges" => Set (ℕ × ℕ)

variable {f g : Set.Iio o → Set.Iio o}

variable {w : List ℕ} {B : Set (Set.Iio o × Set.Iio o)}

variable {E : Set (ℕ × ℕ)} {g' : ℕ × ℕ → Set.Iio o}

variable {m r : ℕ}
local notation "I" => fun n => Set.Ico (κ (n+1)) (κ (n+2))
local notation "K" => fun n => Set.Ico (κ n) (κ (n+1))

def wordList (n m : ℕ) :=
  if n ≤ m then List.sublistsLen (m-n) (List.range m).reverse else []

theorem wordList_length (n m : ℕ) : (wordList n m).length = m.choose n := by
  rw [wordList]
  split
  · rw [List.length_sublistsLen,List.length_reverse,List.length_range,Nat.choose_symm ‹_›]
  exact (Nat.choose_eq_zero_of_lt (lt_of_not_ge ‹_›)).symm

theorem wordList_iff :
    w ∈ wordList n m ↔ SortedBelow m w ∧ n + w.length = m := by
  have r : (List.range m).reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr List.pairwise_lt_range
  by_cases h : n ≤ m
  · rw [wordList,if_pos h,List.mem_sublistsLen]
    constructor
    · rintro ⟨s,t⟩
      exact ⟨⟨r.sublist s,fun _ u => List.mem_range.mp (List.mem_reverse.mp (s.subset u))⟩,
        by omega⟩
    rintro ⟨⟨v,t⟩,e⟩
    exact ⟨List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset v.nodup (fun _ u => List.mem_reverse.mpr (List.mem_range.mpr
        (t _ u)))) v r,by omega⟩
  rw [wordList,if_neg h]
  exact ⟨fun t => (List.not_mem_nil t).elim,fun t => (h (t.2 ▸ Nat.le_add_right _ _)).elim⟩

theorem finite_needed (x₀ : a ∈ (I) n) (x₁ : b ∈ (I) m)
    (y₀ : p ∈ (K) n) (y₁ : q ∈ (K) m) :
    (∀ w ∈ wordList n m, b ≤ product z w a → q < ground z w p) ↔
      ∀ w, b ≤ product z w a → q < ground z w p := by
  rw [←needed_iff z x₀ x₁ y₀ y₁]
  simp only [Needed,wordList_iff,and_imp]

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.wordList_length
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.wordList_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.finite_needed
