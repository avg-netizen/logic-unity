import LogicUnity.CrossRepo.JointPinsWellorderCoreAdjoint

/-!
# The hull depth is determined by the cut. Evaluation closes the whole hull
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

theorem InHull.depth (t : InHull z a) (m : a < κ n) : HullLevel z n a := by
  induction n generalizing a with
  | zero => exact m
  | succ n ih =>
    obtain ⟨f,w,v⟩ := t.generated z
    apply HullLevel.into z w
    have u := w.pull z (seed_below z (a:=κ n) m)
    exact ((base_seed z).both z u).mono z (fun _ h => ih (v _ h.1) h.2)

theorem depth_iff : HullLevel z n a ↔ InHull z a ∧ a < κ n :=
  ⟨fun h => ⟨⟨n,h⟩,h.lt z⟩,fun h => h.1.depth z h.2⟩

theorem InHull.into (t : Value z (c₀) f a) (w : large (fun x => InHull z (f x))) :
    InHull z a := by
  obtain ⟨n,l⟩ := orbit_cofinal z a
  have u := t.pull z (seed_below z (a:=κ n)
    (l.trans_le ((A).act_strictMono z).le_apply))
  exact ⟨n+1,HullLevel.into z t ((w.both z u).mono z
    (fun _ q => q.1.depth z q.2))⟩

theorem InHull.capSup (m : d ≤ c₀) (t : ∀ i < d, InHull z (f i))
    (l : ∀ i < d, f i ≤ a) : InHull z (Windows.capSup d f) := by
  obtain ⟨n,b⟩ := orbit_cofinal z a
  have u (i) (v : i < d) := (t i v).depth z ((l i v).trans_lt b)
  rcases m.eq_or_lt with e|r
  · subst d
    exact ⟨n+1,HullLevel.diagonal z (fun _ h => (u _ h).more z)⟩
  exact ⟨n,HullLevel.short z r u⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.InHull.depth
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.depth_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.InHull.into
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.InHull.capSup
