import LogicUnity.CrossRepo.JointPinsWellorderSeparator
import LogicUnity.CrossRepo.JointPinsWellorderNumbered

/-!
# Reflection on a single separated assignment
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
local notation "act" => Bounds.actions A z
variable {β : Type} [LinearOrder β] {S : Set β} {p : β → Set.Iio o}
variable {u : ℕ → β → β} {a : β} {b : Set.Iio o}

def Separated (S : Set β) (p : β → O) :=
  ∃ d, ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ t, FromBelow z d t ∧ p a ≤ t ∧ t < p b

theorem Separated.cut (m : S.Countable) (c : ∀ k a, a ∈ S → u k a ∈ S)
    (v : Rates u (Bounds.tail act) S p) (h : Separated z S p)
    (r : a ∈ S) (l : p a ≤ (j) b) : ∃ q, Rates u act S q ∧ q a ≤ b := by
  obtain ⟨e,w⟩ := m.exists_eq_range ⟨a,r⟩
  obtain ⟨d,t⟩ := h
  have y (i : ℕ) : e i ∈ S := w.symm ▸ Set.mem_range_self _
  have k : Separates z (numbered u e) (p ∘ e) d :=
    fun i f s => t _ (y i) _ (y f) s
  have z' : (p ∘ e) (Function.invFun e a) ≤ (j) b :=
    (congrArg p (Bounds.named w _ r)).trans_le l
  obtain ⟨q,u,d⟩ := k.image_le z (v.numbered_solves w) z'
  exact ⟨_,unnumber w c u,d⟩

theorem BoundedSeeds.separated (h : BoundedSeeds z) (m : S.Countable)
    (k : S.Nonempty) (c : ∀ i a, a ∈ S → u i a ∈ S)
    (v : Optimal u (Bounds.tail act) S p) : Separated z S p := by
  obtain ⟨e,w⟩ := m.exists_eq_range k
  let l : (numbered u e).Feasible (Bounds.tail act) := ⟨_,v.1.numbered_solves w⟩
  obtain ⟨d,t⟩ := h _ l
  refine ⟨d,fun a r a' r' b => ⟨p a,?_,le_rfl,v.1.1 r r' b⟩⟩
  rw [v.formula w c l r]
  exact t _

theorem Separated.push (v : StrictMonoOn p S) : Separated z S ((j) ∘ p) := by
  refine ⟨κ 0,?_⟩
  intro a w b u t
  exact ⟨(j) (p a),FromBelow.constant z _ _,le_rfl,(Horizon.index_strict z.val) (v w u t)⟩


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Separated.cut
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.BoundedSeeds.separated
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Separated.push
