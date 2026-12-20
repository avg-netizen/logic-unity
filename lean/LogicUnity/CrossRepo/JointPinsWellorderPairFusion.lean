import LogicUnity.CrossRepo.JointPinsWellorderSafeVeblen

/-!
# Coordinatewise countable decisions at a pair of ordinal seeds

Though the two seeds may be high, the tests have a common bounded
cut. A countable family of pair events can be imposed at once.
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
variable {p q : Set.Iio o} {α β γ : Ordinal.{u+1}}
namespace Terms

variable {ι : Type*} [Countable ι]

theorem pair_fusion (T : ι → O → O → Prop) (h : ∀ i, Pair z p q (T i)) :
    Pair z p q (fun a b => ∀ i, T i a b) := by
  by_contra k
  obtain ⟨d,e,v,w,rfl,rfl,u⟩ := pair_not z k
  letI : Nonempty (Set.Iio ((j) d)) := ⟨v⟩
  let W := Sum.elim (fun _ : Unit => {s : Set.Iio ((j) d) → Set.Iio d | ¬∀ i, T i (s v).val (s w).val})
    (fun i => {s : Set.Iio ((j) d) → Set.Iio d | T i (s v).val (s w).val})
  obtain ⟨s,l⟩ := (Pres d).fusion' W (Sum.rec (fun _ => u) (fun i => pair_at z v w (h i)))
  exact l (.inl ()) (fun i => l (.inr i))

theorem pair_pick (T : ι → O → O → Prop) (h : Pair z p q (fun a b => ∃ i, T i a b)) :
    ∃ i, Pair z p q (T i) := by
  by_contra k
  have r (i : ι) := pair_not z (Q:=T i) (p:=p) (q:=q) (fun m => k ⟨i,m⟩)
  obtain ⟨_,_,⟨i,l⟩,u⟩ := (pair_and z h (pair_fusion z _ r)).witness z
  exact u i l

theorem pair_iff (p q : O) (T : O → O → Prop) :
    Pair z p q (fun a b => T a b ↔ Pair z p q T) := by
  by_cases h : Pair z p q T
  · exact h.mono z (fun _ _ l => ⟨fun _ => h,fun _ => l⟩)
  exact (pair_not z h).mono z (fun _ _ l => ⟨fun e => (l e).elim,fun e => (h e).elim⟩)


end Terms

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.pair_fusion
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.pair_pick
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.pair_iff
