import LogicUnity.CrossRepo.JointPinsRankPlain

/-!
# Recognizing rank levels without a level predicate

A level has a bounded witness containing all its earlier levels and
itself. Every element of that witness is exactly the union of the
power sets of the earlier elements that are its members. Rank induction
proves that any element of any such witness is a genuine level.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

def InitialLevels (s : Space o) :=
  ∀ d, objMem d s → ∀ x, objMem x d ↔
    ∃ y, objMem y d ∧ objMem y s ∧ objSub x y

theorem InitialLevels.level {s d : Space o} (w : InitialLevels s) (m : objMem d s) :
    belongs (hierarchy o) d := by
  apply in_hierarchy.mpr
  refine ⟨⟨d.val.rank,mem_vonNeumann.mp d.prop⟩,Subtype.ext ?_⟩
  apply ZFSet.ext
  intro x
  change x ∈ V_ d.val.rank ↔ x ∈ d.val
  refine ⟨fun t => ?_,fun t => mem_vonNeumann.mpr (rank_lt_of_mem t)⟩
  obtain ⟨z,hz,l⟩ := lt_rank_iff.mp (mem_vonNeumann.mp t)
  let a : Space o := ⟨z,lower (A := up d) hz⟩
  let b : Space o := ⟨x,mem_vonNeumann.mpr ((mem_vonNeumann.mp t).trans (mem_vonNeumann.mp d.prop))⟩
  obtain ⟨y,u,v,z'⟩ := (w d m a).mp hz
  obtain ⟨i,rfl⟩ := in_hierarchy.mp (InitialLevels.level w v)
  have r : a.val.rank ≤ i.val := subset_vonNeumann.mp ((sub_iff ..).mp z')
  exact (w d m b).mpr ⟨_,u,v,(sub_iff ..).mpr (subset_vonNeumann.mpr (l.trans r))⟩
termination_by d.val.rank
decreasing_by exact rank_lt_of_mem u

variable (ho : IsSuccPrelimit o)

include ho in
theorem level_iff (d : Space o) :
    belongs (hierarchy o) d ↔ ∃ s, objMem d s ∧ InitialLevels s := by
  refine ⟨?_, fun ⟨_,m,w⟩ => w.level m⟩
  intro v
  obtain ⟨i,rfl⟩ := in_hierarchy.mp v
  let T := collect (fun x : Space o => belongs (hierarchy o) x ∧ x.val.rank ≤ i.val)
  have l : T.val.rank ≤ succ i.val := by
    refine rank_le_iff.mpr fun x t => ?_
    let a : Space o := ⟨x,lower (A := T) t⟩
    have q : belongs T a := t
    exact ((collected.mp q).2).trans_lt (lt_succ _)
  let s : Space o := ⟨T.val,mem_vonNeumann.mpr (l.trans_lt (ho.succ_lt i.prop))⟩
  have mem (x) : objMem x s ↔ belongs (hierarchy o) x ∧ x.val.rank ≤ i.val :=
    collected
  refine ⟨s, (mem _).mpr ⟨in_hierarchy.mpr ⟨i,rfl⟩,?_⟩,?_⟩
  · exact (subset_vonNeumann.mp (show (levels o i).val ⊆ V_ i.val from fun _ h => h))
  intro d m x
  obtain ⟨p,b⟩ := (mem d).mp m
  rw [(tower o d).mp p x]
  constructor
  · rintro ⟨y,u,t,k⟩
    exact ⟨_,u,(mem y).mpr ⟨t,(rank_lt_of_mem u).le.trans b⟩,k⟩
  rintro ⟨y,u,t,k⟩
  exact ⟨_,u,((mem y).mp t).1,k⟩

theorem Plain.sub (i j : I) :
    Plain (o := o) (fun x => objSub (x i) (x j)) := by
  unfold objSub
  apply Plain.allObj
  exact Plain.imp (Plain.member _ _) (Plain.member _ _)

theorem Plain.initialLevels (i : I) :
    Plain (o := o) (fun x => InitialLevels (x i)) := by
  unfold InitialLevels
  apply Plain.allObj
  apply Plain.imp (Plain.member _ _)
  apply Plain.allObj
  apply Plain.iff (Plain.member _ _)
  apply Plain.exObj
  exact Plain.conj (Plain.member _ _) (Plain.conj (Plain.member _ _) (Plain.sub _ _))

include ho in
theorem named_levels : Named (hierarchy o) := by
  unfold Named
  have k : Plain (fun x : Unit → Space o =>
      ∃ s, objMem (x ()) s ∧ InitialLevels s) := by
    apply Plain.exObj
    exact Plain.conj (Plain.member _ _) (Plain.initialLevels _)
  exact k.congr (fun x => (level_iff ho (x ())).symm)

include ho in
theorem Visible.plain {ι : Type} {R : (ι → Space o) → Prop} (v : Visible R) : Plain R := by
  obtain ⟨S,h,rfl⟩ := v
  have f : Form (I := Empty ⊕ ι) (fun x y => S (y ()) (x ∘ .inr)) := h ()
  exact (f.plain (fun _ => hierarchy o) (fun _ => named_levels ho)).rename
    (Sum.elim Empty.elim id)

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.InitialLevels.level
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.level_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.named_levels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Visible.plain
