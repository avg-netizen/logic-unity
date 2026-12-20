import LogicUnity.CrossRepo.JointPinsWellorderWindowUltraProjection

/-!
# An exact all-orders criterion with one strict comparison

For a countable assignment keep every weak comparison. Only
one strict inequality between two sequences modulo a proposed
ultrafilter must survive, along with one strict upper bound.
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

def SingleStrict :=
  ∀ (x : ℕ → O) (i : ℕ) (d : O) (W : Ultrafilter (ℕ × ℕ)),
    x i < (j) d → distinguishes W x →
      ∃ y, WeakProjection z x y ∧ y i < d ∧ distinguishes W y

theorem Earliest.rigid (h : Earliest z p d) :
    ∃ (R : Bounds.Problem) (u : R.Feasible shifted) (i : ℕ) (W : Ultrafilter (ℕ × ℕ)),
      Bounds.Problem.least u i = p ∧ Rigid z R i p W := by
  obtain ⟨R,u,i,e⟩ := h.witness.global z
  obtain ⟨a,t⟩ := (seed_below z h.witness.1.top).witness z
  obtain ⟨W,v⟩ := Windows.rigid z
    (fun _ w => e.symm.trans_le (Bounds.Problem.minimum u w i))
    (h.witness.1.bot _ t) (h.value_principal z)
  exact ⟨R,u,i,W,e,v⟩

theorem single_strict_iff : SingleStrict z ↔ Bounds.Solvable act := by
  constructor
  · intro h
    by_contra v
    obtain ⟨p,d,r⟩ := (earliest_iff z).mpr v
    obtain ⟨R,u,i,W,e,t⟩ := r.rigid z
    have m := Bounds.Problem.solves_least u
    obtain ⟨_,w,b,c⟩ := h _ _ _ _ (e.trans_lt r.witness.1.top) (t.distinguished z m)
    exact (r.witness.1.bot _ b).not_ge (t.upper z m w c)
  intro h x i d W t v
  obtain ⟨y,m,b,u⟩ := projection z h x t
  exact ⟨y,m,b,Filter.mem_of_superset v (fun _ => u _ _)⟩

theorem SingleStrict.tests (h : SingleStrict z) : Critical ∧ Tables :=
  ⟨((single_strict_iff z).mp h).critical,((single_strict_iff z).mp h).tables⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Earliest.rigid
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.single_strict_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.SingleStrict.tests
