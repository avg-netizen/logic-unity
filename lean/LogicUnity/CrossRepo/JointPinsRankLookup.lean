import LogicUnity.CrossRepo.JointPinsRankSamples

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
  let p := max ω d.val.rank
  have w : p < o := max_lt h.omegaIndex.prop (mem_vonNeumann.mp d.prop)
  let b : Set.Iio o := ⟨_,ho.succ_lt (ho.succ_lt (ho.succ_lt (ho.succ_lt w)))⟩
  refine ⟨b,l,fun x z => ?_⟩
  let A := ZFSet.range fun i => pair (l i).val (x i).val
  have r : A.rank ≤ succ (succ (succ p)) := by
    refine rank_le_iff.mpr fun y m => ?_
    obtain ⟨i,rfl⟩ := mem_range.mp m
    have l' : (l i).val.rank ≤ p := (rank_lt.mp (h.slot_lt _)).le.trans (le_max_left ..)
    have r' : (x i).val.rank ≤ p := (rank_lt_of_mem (z i)).le.trans (le_max_right ..)
    exact (pair_bound l' r').trans_lt (lt_succ _)
  have m : A.rank < b.val := r.trans_lt (lt_succ _)
  refine ⟨⟨A,mem_vonNeumann.mpr (m.trans b.prop)⟩,rank_lt.mpr m,fun i => ?_⟩
  refine read_eq ?_ ?_
  · unfold Eval
    change pair (l i).val (x i).val ∈ ZFSet.range (fun i => pair (l i).val (x i).val)
    exact mem_range.mpr ⟨i,rfl⟩
  intro y hy
  change pair (l i).val y.val ∈ ZFSet.range (fun i => pair (l i).val (x i).val) at hy
  obtain ⟨j,t⟩ := mem_range.mp hy
  obtain rfl := k (Subtype.ext (pair_inj.mp t).1 : l j = l i)
  exact Subtype.ext (pair_inj.mp t).2.symm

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
