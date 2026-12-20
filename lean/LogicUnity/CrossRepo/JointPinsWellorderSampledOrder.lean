import LogicUnity.CrossRepo.JointPinsWellorderProfiles

/-!
# Ordinary well-foundedness and preservation at countable inputs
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

theorem Preserves.wf (h : Preserves z β) : WellFoundedLT β := by
  constructor
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨g,t⟩
  apply h (fun n _ => g n) (fun _ => κ 0)
  intro i
  exact (pair_all z _ _).mono z (fun _ _ _ => t i)

theorem sampled_countable (β : Type*) [LinearOrder β] [Countable β] [WellFoundedLT β] :
    Preserves z β := by
  intro f x m
  have h (n) : ∃ a, Seed z (x n) (fun s => f n s = a) :=
    Seed.pick z (fun a s => f n s = a) (SeedAll z _ _ fun _ => ⟨_,rfl⟩)
  choose r t using h
  have l (n) : r (n+1) < r n := by
    obtain ⟨_,_,⟨u,b⟩,v⟩ := (((m n).first z (t n)).last z (t (n+1))).witness z
    exact v.symm.trans_lt (b.trans_eq u)
  exact (wellFounded_iff_isEmpty_descending_chain.mp wellFounded_lt).false ⟨r,l⟩

theorem sampled_countable_iff (β : Type*) [LinearOrder β] [Countable β] :
    Preserves z β ↔ WellFoundedLT β :=
  ⟨fun t => t.wf z,fun _ => sampled_countable z _⟩

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Preserves.wf
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.sampled_countable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.sampled_countable_iff
