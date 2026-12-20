import LogicUnity.CrossRepo.JointPinsWellorderWindowResidue

/-!
# Ordering residues and tie ranks in one countable well-order

The keys may use arbitrary ordinal ranks. Only their countable
range has to be represented uniformly in the intervals.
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

variable {y g : ℕ → Set.Iio o} {r : ℕ → Ordinal.{0}}

noncomputable def keys (y : ℕ → O) (r : ℕ → Ordinal.{0}) (i : ℕ) :
    Ordinal.{u+1} ×ₗ Ordinal.{0} := toLex (residue (y i),r i)

theorem keys_lt :
    keys y r i < keys y r l ↔
    residue (y i) < residue (y l) ∨ residue (y i) = residue (y l) ∧ r i < r l :=
  Prod.Lex.lt_iff

theorem records (y : ℕ → O) (r : ℕ → Ordinal.{0}) :
    ∃ (Y : Type (u+1)) (_ : LinearOrder Y) (_ : WellFoundedLT Y)
      (_ : Countable Y) (v : ℕ → Y), ∀ i l, keys y r i < keys y r l ↔ v i < v l := by
  let S := Set.range (keys y r)
  letI : Countable S := (Set.countable_range _).to_subtype
  let Y := Shrink.{u+1} S
  let w := (equivShrink.{u+1} S).symm
  letI : LinearOrder Y := LinearOrder.lift' w w.injective
  have h : StrictMono (fun i : Y => (w i).val) := fun _ _ l => l
  let t := fun i => w.symm (⟨keys y r i,i,rfl⟩ : S)
  refine ⟨Y,inferInstance,h.wellFoundedLT,w.injective.countable,t,?_⟩
  intro i l
  rw [←h.lt_iff_lt]
  simp only [t,Equiv.apply_symm_apply]

structure Padded (y : ℕ → O) (r : ℕ → Ordinal.{0}) (g : ℕ → O) : Prop where
  floor : ∀ i, base (y i) ≤ g i
  below : ∀ i d, Remote d → y i < d → g i < d
  strict : ∀ i l, y l ≤ y i → (y l = y i → r l < r i) → g l < g i
  weak : ∀ i k l, y l ≤ (U) k (y i) → (y l = (U) k (y i) → r l ≤ r i) →
    g l ≤ (U) k (g i)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.keys_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.records
