import LogicUnity.CrossRepo.JointPinsWellorderWindowWordStrict

/-!
# An exact criterion with strict word inequalities alone

The input is just a pair of cofinal sequences modulo one
ultrafilter, and a principal gap. There is no unknown function
on the whole rank and no weak edge in the output test.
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

def WordTest :=
  ∀ p d, PrincipalGap z p d → ∀ x W, CofinalPair z x W →
    ∃ r < d, ∃ E ∈ W, ∃ v, Prices z p r x E v

theorem word_iff : WordTest z ↔ Bounds.Solvable act := by
  rw [←global_iff]
  constructor
  · intro h p d t x W u
    obtain ⟨_,r,E,c,v,q⟩ := h p d t x W u
    obtain ⟨f,m,a,b⟩ := q.build z (t.large z).le
    exact ⟨f,m,a.trans_lt r,Filter.mem_of_superset c (fun e => b e)⟩
  intro h p d t x W u
  obtain ⟨f,m,b,c⟩ := h p d t x W u
  exact ⟨_,b,_,c,_,m.prices z _ (fun _ e => e)⟩

theorem WordTest.tests (h : WordTest z) : Critical ∧ Tables :=
  ⟨((word_iff z).mp h).critical,((word_iff z).mp h).tables⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.word_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.WordTest.tests
