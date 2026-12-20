import LogicUnity.CrossRepo.JointPinsWellorderWindowOffsets

/-!
# Disregarding every bounded label

Use a weak path containing only labels above the threshold and
then one strict comparison. If this relation is well-founded,
its ordinal rank is weakly decreasing on all the retained weak
edges and strictly decreasing at strict comparisons.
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
variable {T : Set (Set.Iio o)}
local notation "low" => margin T
local notation "L" => κ (n+1)
local notation "H" => κ (n+2)
variable {f : Set.Iio o → ℕ → Set.Iio o} {i l : ℕ}
variable {P : ℕ → Prop}
local notation "topAt" => fun y => upper z (x y)
local notation "TailAct" => Bounds.tail (Bounds.actions A z)

variable {s : ℕ}

def High (n : ℕ) (R : Bounds.Problem) (x : ℕ → O) (P : ℕ → Prop) (i l : ℕ) :=
  P i ∧ ∃ k > n+1, R.move k i l ∧ ExactCut z (ceil (x i)) (some k) (ceil (x l))

def Drop (n : ℕ) (R : Bounds.Problem) (x : ℕ → O) (P : ℕ → Prop) (l i : ℕ) :=
  ∃ s, Relation.ReflTransGen (High z n R x P) i s ∧ P s ∧ R.lt l s ∧ ceil (x l) = ceil (x s)

theorem High.prepend (h : High z n R x P i l) (v : Drop z n R x P s l) :
    Drop z n R x P s i := by
  obtain ⟨a,m,r⟩ := v
  exact ⟨a,m.head h,r⟩

theorem high_ranks (t : WellFounded (Drop z n R x P)) :
    ∃ r : ℕ → Ordinal.{0},
      (∀ i l, P i → R.lt l i → ceil (x l) = ceil (x i) → r l < r i) ∧
      (∀ i l, High z n R x P i l → r l ≤ r i) := by
  letI : IsWellFounded ℕ (Drop z n R x P) := ⟨t⟩
  refine ⟨IsWellFounded.rank (Drop z n R x P),?_,?_⟩
  · intro i l b e w
    exact IsWellFounded.rank_lt_of_rel (show Drop z n R x P l i from ⟨i,.refl,b,e,w⟩)
  intro i l h
  rw [IsWellFounded.rank_eq _ l]
  exact Ordinal.iSup_le fun a => succ_le_iff.mpr
    (IsWellFounded.rank_lt_of_rel (h.prepend z a.prop))

theorem pack (n : ℕ) (r : ℕ → Ordinal.{0}) :
    ∃ g : ℕ → O, (∀ i, κ (n+1) ≤ g i ∧ g i < κ (n+2)) ∧
      ∀ i l, r i < r l ↔ g i < g l := by
  let y (i) := Ordinal.lift.{u} (r i)
  let S := Set.range y
  let T := Set.Ico (κ (n+1)) (κ (n+2))
  have h : typeLT S ≤ typeLT T := by
    by_contra! v
    obtain ⟨e⟩ := type_le_iff'.mp v.le
    haveI : Countable S := (Set.countable_range y).to_subtype
    haveI : Uncountable T := wide z (n+1)
    exact not_countable e.injective.countable
  obtain ⟨f⟩ := type_le_iff'.mp h
  let a (i) : S := ⟨y i,Set.mem_range_self i⟩
  refine ⟨fun i => (f (a i)).val,fun i => (f (a i)).prop,?_⟩
  intro i l
  change r i < r l ↔ f (a i) < f (a l)
  rw [f.map_rel_iff]
  exact Ordinal.lift_lt.symm


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.High.prepend
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.high_ranks
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.pack
