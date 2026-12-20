import LogicUnity.CrossRepo.JointPinsWellorderSameProfiles

/-!
# Factoring two comparisons through their joint support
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
variable [LinearOrder σ] [LinearOrder τ]

theorem SameOrder.factor {f : σ ↪o β} {g : τ ↪o β} {r : σ ↪o Y} {s : τ ↪o Y}
    (h : SameOrder (Sum.elim f g) (Sum.elim r s)) :
    ∃ (Z : Type v) (_ : LinearOrder Z) (a : σ ↪o Z) (b : τ ↪o Z) (e : Z ↪o β) (d : Z ↪o Y),
      a.trans e = f ∧ b.trans e = g ∧ a.trans d = r ∧ b.trans d = s := by
  obtain ⟨d,m⟩ := h.range
  let Z := Set.range (Sum.elim f g)
  let e : Z ↪o β := OrderEmbedding.ofStrictMono Subtype.val (fun _ _ u => u)
  let a : σ ↪o Z := OrderEmbedding.ofStrictMono (fun i => ⟨f i,.inl i,rfl⟩)
    (fun _ _ l => f.strictMono l)
  let b : τ ↪o Z := OrderEmbedding.ofStrictMono (fun i => ⟨g i,.inr i,rfl⟩)
    (fun _ _ l => g.strictMono l)
  exact ⟨Z,inferInstance,a,b,e,d,DFunLike.ext _ _ (fun _ => rfl),
    DFunLike.ext _ _ (fun _ => rfl),DFunLike.ext _ _ (fun i => m (.inl i)),
    DFunLike.ext _ _ (fun i => m (.inr i))⟩


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.SameOrder.factor
