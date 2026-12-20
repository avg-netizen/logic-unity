import LogicUnity.CrossRepo.JointPinsWellorderCoreTest

/-!
# Tight ordinal ranks for the intrinsic finite comparisons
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


variable {i l m r : ℕ}
variable {f g : Set.Iio o → Set.Iio o}
local notation "c₀" => κ 0
local notation "c₁" => κ 1

local notation "CoreOrd" => {a : Set.Iio o // Core z a}

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}


def FitsUnder (d : O) (x : State O) := ∀ a ∈ x.1, a < d

def Previous (L : Leveled) (d : O) (x y : State O) :=
  FitsUnder d x ∧ Limit.Less (root L : (initial L).A) x y

structure Scale (L : Leveled) (d : O) (v : State O → O) : Prop where
  strict : ∀ {x y}, Previous L d x y → v x < v y
  tight : ∀ {x a}, a < v x → ∃ y, Previous L d y x ∧ v y = a

theorem Scale.le (u : Scale L d u₀) (w : Scale L e v₀) (t : d ≤ e) (x : State O) :
    u₀ x ≤ v₀ x := by
  suffices h : ∀ a, ∀ y, u₀ y = a → a ≤ v₀ y by exact h _ x rfl
  intro a
  induction a using (wellFounded_lt (α:=O)).induction with
  | h a ih =>
    rintro y rfl
    by_contra! b
    obtain ⟨z,h,g⟩ := u.tight b
    have p : Previous L e z y := ⟨fun i l => (h.1 i l).trans_le t,h.2⟩
    exact (w.strict p).not_ge (ih _ b z g)

theorem Scale.same (u : Scale L d u₀) (x y : State O)
    (e : ∀ b, Previous L d b x ↔ Previous L d b y) : u₀ x = u₀ y := by
  apply le_antisymm
  · by_contra! t
    obtain ⟨b,v,w⟩ := u.tight t
    exact (u.strict ((e b).mp v)).ne w
  by_contra! t
  obtain ⟨b,v,w⟩ := u.tight t
  exact (u.strict ((e b).mpr v)).ne w

theorem Scale.add (u : Scale L d u₀) (t : State O) (a : O) :
    u₀ (Limit.add (root L : (initial L).A) t a) = u₀ t := by
  apply u.same
  intro b
  simp only [Previous,Limit.add_iff]


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scale.le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scale.same
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scale.add
