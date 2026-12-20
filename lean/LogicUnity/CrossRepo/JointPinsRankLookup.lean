import LogicUnity.CrossRepo.JointPinsRankLabels

/-!
# Coding arbitrary finite relations

No definability assumption on the relation is needed. Store one
bounded graph per admitted tuple, collected into a parameter of the
source rank.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon
variable {ho : IsSuccPrelimit o} {a : (horizon ho).Arrow}
local notation "κ" => firstMove a

universe v w
variable {P : Type v} {Ω : Type w}

namespace Carrier
variable {D : Carrier a.val Ω P}

def Lookup (t : Space o) (l v : I → Space o) :=
  ∃ x, objMem x t ∧ ∀ i, read x (l i) = v i

theorem lookup_form [Finite I] (t : J) (l v : I → J) :
    Form (o:=o) (J:=Unit) (fun x _ => Lookup (x t) (x ∘ l) (x ∘ v)) := by
  unfold Lookup
  apply Form.exObj
  apply Form.conj (Form.member _ _)
  apply Form.finite
  exact fun _ => Form.value _ _ _

theorem tuple_code (h : Strong a.val) (d : Space o) [Finite I] :
    ∃ (b : Set.Iio o) (l : I → Space o), ∀ x : I → Space o, (∀ i, objMem (x i) d) →
      ∃ c, objMem c (levels o b) ∧ ∀ i, read c (l i) = x i := by
  classical
  letI := Fintype.ofFinite I
  let l := fun i : I => h.slot (Fintype.equivFin I i).val
  have k : Function.Injective l := fun _ _ t =>
    (Fintype.equivFin I).injective (Fin.ext (h.slot_inj t))
  obtain ⟨b,w⟩ := label_code h d l k (fun _ => h.slot_lt _)
  exact ⟨b,l,w⟩

theorem relation (D : Carrier a.val Ω P) (h : Strong a.val) [Finite I]
    (R : (I → Ω) → Prop) :
    ∃ (t : Space o) (l : I → Space o), ∀ s, Lookup t l (D.src ∘ s) ↔ R s := by
  obtain ⟨b,l,u⟩ := tuple_code (I:=I) h D.dom
  choose c v m using fun s : I → Ω => u (D.src ∘ s) (fun _ => D.src_mem _)
  let t := before b fun z => ∃ s, R s ∧ c s = z
  refine ⟨t,l,fun s => ⟨?_,fun r => ⟨c s,mem_before.mpr ⟨v s,s,r,rfl⟩,m s⟩⟩⟩
  rintro ⟨z,w,e⟩
  obtain ⟨p,r,rfl⟩ := (mem_before.mp w).2
  have q : p = s := funext fun i => D.src.injective ((m p i).symm.trans (e i))
  exact q ▸ r

end Carrier


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.lookup_form
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.tuple_code
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.relation
