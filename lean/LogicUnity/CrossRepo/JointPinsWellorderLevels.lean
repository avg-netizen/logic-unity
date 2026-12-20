import LogicUnity.CrossRepo.JointPinsWellorderBounded

/-!
# The class of levels is fixed

Each genuine level consists exactly of the subsets of its earlier
levels. Conversely any set satisfying that equation for the class of
genuine levels equals the level at its rank. Rank induction gives
uniqueness for the recursively defined class.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

variable {I J : Type}

def objSub (x y : Space o) := ∀ z, objMem z x → objMem z y

theorem sub_iff (x y : Space o) : objSub x y ↔ x.val ⊆ y.val :=
  ⟨fun h _ t => h ⟨_,lower (A := up x) t⟩ t,fun h _ t => h t⟩

def Tower (A : Universe o) :=
  ∀ d, belongs A d ↔ ∀ x, objMem x d ↔ ∃ y, objMem y d ∧ belongs A y ∧ objSub x y

noncomputable def hierarchy (o : Ordinal.{u}) :=
  collect (fun x : Space o => ∃ i, levels o i = x)

theorem in_hierarchy {x : Space o} : belongs (hierarchy o) x ↔ ∃ i, levels o i = x :=
  collected

theorem tower (o : Ordinal.{u}) : Tower (hierarchy o) := by
  intro d
  rw [in_hierarchy]
  constructor
  · rintro ⟨i,rfl⟩ x
    constructor
    · intro t
      have s : x.val.rank < i.val := mem_vonNeumann.mp t
      let j : Set.Iio o := ⟨x.val.rank,s.trans i.prop⟩
      exact ⟨levels o j,vonNeumann_mem_of_lt s,in_hierarchy.mpr ⟨j,rfl⟩,
        (sub_iff ..).mpr (subset_vonNeumann_self _)⟩
    rintro ⟨y,t,_,h⟩
    exact mem_vonNeumann_of_subset ((sub_iff ..).mp h) t
  intro h
  refine ⟨⟨d.val.rank,mem_vonNeumann.mp d.prop⟩,Subtype.ext ?_⟩
  apply ZFSet.ext
  intro x
  change x ∈ V_ d.val.rank ↔ x ∈ d.val
  refine ⟨fun t => ?_,fun t => mem_vonNeumann.mpr (rank_lt_of_mem t)⟩
  obtain ⟨z,hz,l⟩ := lt_rank_iff.mp (mem_vonNeumann.mp t)
  let a : Space o := ⟨z,lower (A := up d) hz⟩
  let b : Space o := ⟨x,mem_vonNeumann.mpr ((mem_vonNeumann.mp t).trans (mem_vonNeumann.mp d.prop))⟩
  obtain ⟨y,u,v,w⟩ := (h a).mp hz
  obtain ⟨i,rfl⟩ := in_hierarchy.mp v
  have r : a.val.rank ≤ i.val := subset_vonNeumann.mp ((sub_iff ..).mp w)
  exact (h b).mpr ⟨_,u,in_hierarchy.mpr ⟨i,rfl⟩,
    (sub_iff ..).mpr (subset_vonNeumann.mpr (l.trans r))⟩

theorem tower_unique {A B : Universe o} (a : Tower A) (b : Tower B) (d : Space o) :
    belongs A d ↔ belongs B d := by
  rw [a d,b d]
  apply forall_congr'
  intro x
  apply iff_congr Iff.rfl
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  exact and_congr (tower_unique a b y) Iff.rfl
termination_by d.val.rank
decreasing_by exact rank_lt_of_mem hy

theorem Form.sub (i j : I) : Form (o := o) (J := J) (fun x _ => objSub (x i) (x j)) := by
  unfold objSub
  apply Form.allObj
  exact Form.imp (Form.member _ _) (Form.member _ _)

theorem Form.tower (i : J) : Form (o := o) (I := I) (fun _ y => Tower (y i)) := by
  unfold Tower
  apply Form.allObj
  apply Form.iff (Form.hold _ _)
  apply Form.allObj
  apply Form.iff (Form.member _ _)
  apply Form.exObj
  exact Form.conj (Form.member _ _) (Form.conj (Form.hold _ _) (Form.sub _ _))

theorem fixed_hierarchy (e : Elementary o) : e (hierarchy o) = hierarchy o := by
  have h : Tower (e (hierarchy o)) :=
    ((Form.tower ()).transfer e (Empty.elim : Empty → Space o) (fun _ => hierarchy o)).mp (tower o)
  exact class_ext (tower_unique h (tower o))

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.tower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.tower_unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.fixed_hierarchy
