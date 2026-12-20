import LogicUnity.CrossRepo.JointPinsWellorderCoreExact

/-!
# Iterating the single critical seed over levels strictly below it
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

local notation "boundedAt" => @Limit.Bounded (Set.Iio o) (initial L) (root L)
local notation "twinAt" => @Limit.Twin (Set.Iio o) _ (initial L) (root L)
local notation "pointAt" => @Limit.single (Set.Iio o) (initial L) (root L)
variable {F G : Finset (Set.Iio o)}


def HullLevel : ℕ → O → Prop
  | 0, a => a < c₀
  | n+1, a => ∃ f, Value z (c₀) f a ∧ ∀ b < c₀, HullLevel n (f b)

theorem base_seed : Seed z (c₀) (fun a => a < c₀) :=
  seed_below z (kappa_lt_succ A z 0)

theorem HullLevel.constant (n : ℕ) (t : a < c₀) : HullLevel z n a := by
  induction n with
  | zero => exact t
  | succ n ih =>
    have u := Value.constant z (c₀) a
    rw [show (j) a = a from (A).crit_fix _ _ t] at u
    exact ⟨_,u,fun _ _ => ih⟩

theorem HullLevel.layer (t : HullLevel z n a) : Layer z n a := by
  induction n generalizing a with
  | zero => exact (show a < c₀ from t).trans (kappa_lt_succ A z 0)
  | succ n ih =>
    obtain ⟨f,r,s⟩ := t
    exact ⟨r.generates z,(base_seed z).push z r (fun _ _ u e => e ▸ ih (s _ u))⟩

theorem HullLevel.into (t : Value z (c₀) f a)
    (r : Seed z (c₀) (fun x => HullLevel z n (f x))) : HullLevel z (n+1) a := by
  classical
  let g := fun x => if HullLevel z n (f x) then f x else x
  obtain ⟨b,w⟩ := Value.total z (c₀) g
  have e : b = a := (w.eq z t).mpr (r.mono z (fun _ h => if_pos h))
  refine ⟨g,e ▸ w,?_⟩
  intro x h
  unfold g
  split
  · assumption
  exact HullLevel.constant z n h

theorem HullLevel.lt (t : HullLevel z n a) : a < κ n := by
  induction n generalizing a with
  | zero => exact t
  | succ n ih =>
    obtain ⟨f,r,s⟩ := t
    exact Seed.lt z ((base_seed z).push z r
      (W:=fun x => x < κ n) (fun _ _ u e => e ▸ ih (s _ u)))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HullLevel.constant
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HullLevel.layer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HullLevel.into
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HullLevel.lt
