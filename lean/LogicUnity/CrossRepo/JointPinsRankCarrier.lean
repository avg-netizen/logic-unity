import LogicUnity.CrossRepo.JointPinsRankInstance
import LogicUnity.CrossRepo.GenLos

/-!
# Source and target of a bounded rank embedding

Represent two carriers by a set and its image. In the case of
ordinals, the carriers are the levels strictly below d and below
the image of d. A large event is one forced by a finite test true
at the target tuple with the parameters moved.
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

variable {f : Space o → Space o}

structure Carrier (f : Space o → Space o) (Ω : Type w) (P : Type v) where
  dom : Space o
  src : Ω ↪ Space o
  dst : P ↪ Space o
  source : ∀ x, objMem x dom ↔ ∃ i, src i = x
  target : ∀ x, objMem x (f dom) ↔ ∃ p, dst p = x

noncomputable def ground (d : Set.Iio o) : Set.Iio d ↪ Space o where
  toFun i := levels o i.val
  inj' := fun _ _ h => Subtype.ext ((levels o).injective h)

theorem ground_mem (d : Set.Iio o) (x : Space o) :
    (objMem x (levels o d) ∧ belongs (hierarchy o) x) ↔ ∃ i, ground d i = x := by
  constructor
  · rintro ⟨m,u⟩
    obtain ⟨j,rfl⟩ := in_hierarchy.mp u
    exact ⟨⟨j,level_lt.mp m⟩,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨level_lt.mpr i.prop,in_hierarchy.mpr ⟨_,rfl⟩⟩

noncomputable def Strong.initial (h : Strong a.val) (d : Set.Iio o) :
    Carrier a.val (Set.Iio d) (Set.Iio (Horizon.index a d)) where
  dom := before d (belongs (hierarchy o))
  src := ground d
  dst := ground (Horizon.index a d)
  source x := mem_before.trans (ground_mem d x)
  target := by
    let s := before d (belongs (hierarchy o))
    have t : Form (o:=o) (I:=Fin 2) (J:=Unit)
        (fun v L => ∀ x, objMem x (v 1) ↔ objMem x (v 0) ∧ belongs (L ()) x) := by
      apply Form.allObj
      exact Form.iff (Form.member _ _) (Form.conj (Form.member _ _) (Form.hold _ _))
    have w : ∀ x, objMem x (a.val s) ↔ objMem x (a.val (levels o d)) ∧ belongs (hierarchy o) x :=
      (h.form t ![levels o d,s]).mp (fun _ => mem_before)
    rw [←show levels o (Horizon.index a d) = a.val (levels o d) from point_index a d] at w
    exact fun x => (w x).trans (ground_mem _ _)

namespace Carrier
variable (D : Carrier f Ω P)

def Large (T : Set (P → Ω)) :=
  ∃ c : Frame o P, c.Holds f D.dst ∧ ∀ s, c.Holds id (D.src ∘ s) → s ∈ T

theorem src_mem (i : Ω) : objMem (D.src i) D.dom := (D.source _).mpr ⟨i,rfl⟩
theorem dst_mem (p : P) : objMem (D.dst p) (f D.dom) := (D.target _).mpr ⟨p,rfl⟩

theorem large_univ : D.Large Set.univ := by
  let c : Frame o P :=
    ⟨Unit,inferInstance,fun _ => .inl D.dom,fun x _ => x () = x (),Form.eq _ _⟩
  exact ⟨c,rfl,fun _ _ => trivial⟩

variable {D} {S T : Set (P → Ω)}

theorem Large.mono (w : D.Large S) (l : S ⊆ T) : D.Large T := by
  obtain ⟨c,t,u⟩ := w
  exact ⟨c,t,fun s h => l (u s h)⟩

theorem Large.inter (w : D.Large S) (l : D.Large T) : D.Large (S ∩ T) := by
  obtain ⟨c,t,u⟩ := w
  obtain ⟨d,v,r⟩ := l
  exact ⟨c.join d,⟨t,v⟩,fun s m => ⟨u s m.1,r s m.2⟩⟩

end Carrier


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.ground_mem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.initial
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.large_univ
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.Large.inter
