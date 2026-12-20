import LogicUnity.CrossRepo.JointPinsWellorderCoreScaleImage

/-!
# Computing intrinsic comparison ranks by iterating one fixed critical seed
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

variable {α β : Type} [Fintype α] [Fintype β]
variable {w₁ : α → Set.Iio o} {w₂ : β → Set.Iio o}
variable {v₁ : Set.Iio o → α → Set.Iio o} {v₂ : Set.Iio o → β → Set.Iio o}


def Early (a : O) := a < c₀ ∨ ∃ n, a = κ n

theorem Early.sample (u : Early z a) :
    ∃ f, Value z (c₀) f a ∧ ∀ b < c₀, Early z (f b) := by
  rcases u with t|⟨_|n,rfl⟩
  · have e : (j) a = a := (A).crit_fix _ _ t
    have p := Value.constant z (c₀) a
    rw [e] at p
    exact ⟨fun _ => a,p,fun _ _ => .inl t⟩
  · exact ⟨id,Value.refl z _,fun _ h => .inl h⟩
  exact ⟨fun _ => κ n,Value.constant z _ _,fun _ _ => .inr ⟨n,rfl⟩⟩

theorem height_layer (h : validAt) (n i : ℕ) {t : Fin m → O} (r : ∀ k, Early z (t k)) :
    Layer z n (heightAt z h n (placed i t)) := by
  induction n generalizing t with
  | zero => exact height_lt z h 0 _
  | succ n ih =>
    choose g v e using fun k => (r k).sample z
    let f := fun a k => g k a
    have w : RealTuple z (c₀) f t := v
    have y := w.scale z (height_scale z h n) (height_scale z h (n+1)) i
    refine ⟨y.generates z,?_⟩
    have c : Seed z (c₀) (fun a => a < c₀) :=
      seed_below z (kappa_lt_succ A z 0)
    exact c.push z y (fun _ _ u l => l ▸ ih (t:=f _) (fun k => e k _ u))

theorem height_step (h : validAt) (k n i : ℕ) (r : k ≤ n) (t : Fin m → O) :
    heightAt z h (n+1) (placed i ((U) k ∘ t)) = (U) k (heightAt z h n (placed i t)) := by
  apply Scale.image (D k) (height_scale z h n)
  change Scale L ((U) k (κ n)) (heightAt z h (n+1))
  rw [next_critical z r]
  exact height_scale z h (n+1)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Early.sample
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.height_layer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.height_step
