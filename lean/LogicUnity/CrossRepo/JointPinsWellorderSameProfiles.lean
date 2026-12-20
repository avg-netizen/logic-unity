import LogicUnity.CrossRepo.JointPinsWellorderSameOrder

/-!
# Simultaneous realization of all two-support tests

The carrier of the realized order is countable even when the ambient
rank, or the input well-order, is in a larger universe.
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


universe v
variable {β : Type v} [LinearOrder β]
variable {ι : Type*} {p q : Set.Iio o}
variable {x : ι → Set.Iio o} {f : ι → Set.Iio o → β}
open Terms
universe w
variable {Y : Type w} [LinearOrder Y] {σ τ : Type*}

theorem Preserves.profiles [Countable ι] (h : Preserves z β)
    (x : ι → O) (S : ι → Type*) [∀ i, Countable (S i)] (t : ∀ i, O → S i → β) :
    ∃ (Z : Type) (_ : LinearOrder Z) (_ : WellFoundedLT Z) (_ : Countable Z)
      (v : ∀ i, S i → Z), ∀ i k, Pair z (x i) (x k) (fun a b =>
        SameOrder (Sum.elim (t i a) (t k b)) (Sum.elim (v i) (v k))) := by
  let p := fun r : Σ i, S i => x r.1
  let w := fun (r : Σ i, S i) (a : O) => t r.1 a r.2
  obtain ⟨Z,m,u,l,v,b⟩ := Before.realize z (h.before z p w)
  refine ⟨Z,m,u,l,fun i s => v ⟨i,s⟩,?_⟩
  intro i k
  exact pair_union z (t i) (t k) _ _
    (fun a c => b ⟨i,a⟩ ⟨i,c⟩) (fun a c => b ⟨k,a⟩ ⟨k,c⟩)
    (fun a c => b ⟨i,a⟩ ⟨k,c⟩) (fun a c => b ⟨k,a⟩ ⟨i,c⟩)

theorem SameOrder.first {f : σ → β} {g : τ → β} {r : σ → Y} {s : τ → Y}
    (h : SameOrder (Sum.elim f g) (Sum.elim r s)) : SameOrder f r :=
  fun i k => h (.inl i) (.inl k)

theorem SameOrder.second {f : σ → β} {g : τ → β} {r : σ → Y} {s : τ → Y}
    (h : SameOrder (Sum.elim f g) (Sum.elim r s)) : SameOrder g s :=
  fun i k => h (.inr i) (.inr k)

theorem SameOrder.strict [LinearOrder σ] {f : σ → β} {g : σ → Y}
    (h : SameOrder f g) (s : StrictMono f) : StrictMono g :=
  fun i k u => (h i k).mp (s u)

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Preserves.profiles
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.SameOrder.strict
