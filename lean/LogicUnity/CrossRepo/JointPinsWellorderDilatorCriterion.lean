import LogicUnity.CrossRepo.JointPinsWellorderLiftDilator
import LogicUnity.CrossRepo.JointPinsWellorderSampledOrder

/-!
# An exact dilator test at one pure rank self-embedding

For a countable trace the preservation principle lifts exactly
the predilators which carry well-orders to well-orders.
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


open RnDilatorIteratedCollapse (Predilator Dilator Trace normalForm_exists_unique compEmb)
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]
variable {σ τ : Type} [LinearOrder σ] [LinearOrder τ]
variable {p q : Set.Iio o}

def SampledDilator (P : Predilator) :=
  ∀ (X : Type) [LinearOrder X], Preserves z X → Preserves z (P.obj X)

theorem SampledDilator.preserves {P : Predilator} (h : SampledDilator z P)
    (X : Type) [LinearOrder X] [WellFoundedLT X] : WellFoundedLT (P.obj X) := by
  constructor
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨a,t⟩
  let S := ⋃ n : ℕ, (P.supp (a n) : Set X)
  haveI : Countable S := (Set.countable_iUnion (fun n => (P.supp (a n)).countable_toSet)).to_subtype
  let e : S ↪o X := OrderEmbedding.ofStrictMono Subtype.val (fun _ _ l => l)
  have m (n) : ∃ b, P.map e b = a n :=
    P.supp_cond e (a n) fun x v => ⟨⟨x,Set.mem_iUnion.mpr ⟨n,v⟩⟩,rfl⟩
  choose b w using m
  have u (n) : b (n+1) < b n := by
    rw [← (P.map e).lt_iff_lt,w,w]
    exact t n
  have k := (h S (sampled_countable z S)).wf z
  exact (wellFounded_iff_isEmpty_descending_chain.mp k.wf).false ⟨b,u⟩

theorem sampled_dilator_iff (P : Predilator) [Countable (RnDilatorIteratedCollapse.Trace P)] :
    SampledDilator z P ↔ ∀ (X : Type) [LinearOrder X] [WellFoundedLT X],
      WellFoundedLT (P.obj X) := by
  refine ⟨fun t => t.preserves z,?_⟩
  intro h X _ m
  let d : Dilator := ⟨P,fun {Y} _ w => (@h Y _ ⟨w⟩).wf⟩
  exact m.dilator z d

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.SampledDilator.preserves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.sampled_dilator_iff
