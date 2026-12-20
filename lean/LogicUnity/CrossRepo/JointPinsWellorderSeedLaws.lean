import LogicUnity.CrossRepo.JointPinsWellorderOrdinals

/-!
# Transporting unary conditions along a pair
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
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
variable {β : Type*} [LinearOrder β] {r : ℕ → Set.Iio o → β}
variable {x : ℕ → Set.Iio o} {p q y w : Set.Iio o}

variable {T W : Set.Iio o → Prop} {Q : Set.Iio o → Set.Iio o → Prop}

theorem Seed.mono (h : Seed z p T) (u : ∀ a, T a → W a) : Seed z p W := by
  obtain ⟨d,b,v,l,k⟩ := h
  exact ⟨d,b,v,l,k.mono fun _ t => u _ t⟩

theorem Seed.self (h : Seed z p T) : Pair z p p (fun a _ => T a) := by
  obtain ⟨d,b,v,l,k⟩ := h
  exact ⟨d,b,v,v,l,l,k⟩

theorem Pair.left (h : Pair z p q Q) (u : ∀ a b, Q a b → T a) : Seed z p T := by
  obtain ⟨d,b,v,w,l,_,k⟩ := h
  exact ⟨d,b,v,l,k.mono fun _ t => u _ _ t⟩

theorem Pair.first (h : Pair z p q Q) (u : Seed z p T) :
    Pair z p q (fun a b => T a ∧ Q a b) := by
  obtain ⟨d,b,v,w,rfl,rfl,k⟩ := h
  have m := pair_at z v v (u.self z)
  exact ⟨d,b,v,w,rfl,rfl,m.inter k⟩

theorem Pair.last (h : Pair z p q Q) (u : Seed z q T) :
    Pair z p q (fun a b => Q a b ∧ T b) := by
  obtain ⟨d,b,v,w,rfl,rfl,k⟩ := h
  have m := pair_at z w w (u.self z)
  exact ⟨d,b,v,w,rfl,rfl,k.inter m⟩

theorem Seed.push (h : Seed z p T) (v : Pair z p q Q)
    (m : ∀ a b, T a → Q a b → W b) : Seed z q W :=
  ((v.first z h).reverse z).left z (fun _ _ t => m _ _ t.1 t.2)

theorem Seed.witness (h : Seed z p T) : ∃ a, T a := by
  obtain ⟨d,b,v,l,k⟩ := h
  letI : Nonempty (Set.Iio ((j) d)) := ⟨v⟩
  obtain ⟨s,w⟩ := Carrier.finite_nonempty z.prop k
  exact ⟨_,w⟩

theorem Seed.both (h : Seed z p T) (v : Seed z p W) : Seed z p (fun a => T a ∧ W a) :=
  ((h.self z).first z v).left z (fun _ _ t => ⟨t.2,t.1⟩)

theorem Seed.pick {ι : Type*} [Countable ι] (P : ι → O → Prop)
    (h : Seed z p (fun a => ∃ i, P i a)) : ∃ i, Seed z p (P i) := by
  obtain ⟨d,b,v,l,k⟩ := h
  obtain ⟨i,t⟩ := pick_one z v P k
  exact ⟨i,d,b,v,l,t⟩


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Seed.push
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Seed.witness
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Seed.both
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Seed.pick
