import LogicUnity.CrossRepo.JointPinsWellorderCoreTimes

/-!
# Addition and multiplication stay at the larger of the two depths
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

local notation "large" => Seed z (κ 0)
variable {φ ψ : Set.Iio o → Set.Iio o}
variable {G : Set.Iio o → Set.Iio o → Set.Iio o}

theorem HullLevel.binary (F : O → O → O) (l : ∀ a b, liftBinary z F a b = F a b)
    (c : ∀ a < c₀, ∀ b < c₀, F a b < c₀) (s : HullLevel z n a)
    (t : HullLevel z n b) : HullLevel z n (F a b) := by
  induction n generalizing a b with
  | zero => exact c _ s _ t
  | succ n ih =>
    obtain ⟨f,u,v⟩ := s
    obtain ⟨g,w,q⟩ := t
    have r := lift_value z F u w
    rw [l] at r
    exact ⟨_,r,fun _ m => ih (v _ m) (q _ m)⟩

theorem InHull.binary (F : O → O → O) (l : ∀ a b, liftBinary z F a b = F a b)
    (c : ∀ a < c₀, ∀ b < c₀, F a b < c₀) (s : InHull z a)
    (t : InHull z b) : InHull z (F a b) := by
  obtain ⟨n,w⟩ := orbit_cofinal z (max a b)
  obtain ⟨u,v⟩ := max_lt_iff.mp w
  exact ⟨n,HullLevel.binary z F l c (s.depth z u) (t.depth z v)⟩

theorem InHull.add (s : InHull z a) (t : InHull z b) : InHull z (plus z a b) :=
  s.binary z (plus z) (exact_sum z) (fun _ l _ r => kappa_add z 0 l r) t

theorem InHull.mul (s : InHull z a) (t : InHull z b) : InHull z (times z a b) :=
  s.binary z (times z) (exact_times z) (fun _ l _ r => kappa_mul z 0 l r) t


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HullLevel.binary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.InHull.add
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.InHull.mul
