import LogicUnity.CrossRepo.JointPinsWellorderRestriction

/-!
# Binary relations and indexed families coded as sets
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

variable {I J : Type}

variable (ho : IsSuccPrelimit o)

noncomputable def couple (ho : IsSuccPrelimit o) (x y : Space o) : Space o := by
  have h : max x.val.rank y.val.rank < o :=
    max_lt (mem_vonNeumann.mp x.prop) (mem_vonNeumann.mp y.prop)
  exact ⟨pair x.val y.val,mem_vonNeumann.mpr
    ((pair_bound (le_max_left ..) (le_max_right ..)).trans_lt (ho.succ_lt (ho.succ_lt h)))⟩

noncomputable def binary (R : Space o → Space o → Prop) : Universe o :=
  collect (fun z => ∃ x y, Ordered z x y ∧ R x y)

include ho in
theorem acts_binary (R : Space o → Space o → Prop) (x y : Space o) :
    Acts (binary R) x y ↔ R x y := by
  change belongs (binary R) (couple ho x y) ↔ _
  rw [binary,collected]
  constructor
  · rintro ⟨u,v,h,t⟩
    have d : pair x.val y.val = pair u.val v.val := h
    exact (show x = u from Subtype.ext (pair_inj.mp d).1).symm ▸
      (show y = v from Subtype.ext (pair_inj.mp d).2).symm ▸ t
  exact fun t => ⟨x,y,rfl,t⟩

noncomputable def graph (f : Space o → Space o) := binary (fun x y => f x = y)

include ho in
theorem codes_graph (f : Space o → Space o) : Codes (graph f) f := acts_binary ho _

def Functional (A : Universe o) :=
  ∀ x y z, Acts A x y → Acts A x z → y = z

def IsMap (A : Universe o) := Functional A ∧ ∀ x, ∃ y, Acts A x y

theorem Codes.isMap {A : Universe o} {f : Space o → Space o} (h : Codes A f) :
    IsMap A :=
  ⟨fun _ _ _ p q => ((h _ _).mp p).symm.trans ((h _ _).mp q),fun _ => ⟨_,(h _ _).mpr rfl⟩⟩

theorem IsMap.codes {A : Universe o} (h : IsMap A) : ∃ f, Codes A f := by
  choose f t using h.2
  exact ⟨f,fun x y => ⟨fun u => h.1 x _ y (t x) u,fun d => d ▸ t x⟩⟩

abbrev BinaryTest (o : Ordinal.{u}) := (Fin 2 → Space o) → Prop

def slice (T : Universe o) (i : Space o) : BinaryTest o :=
  fun u => ∃ z, Ordered z (u 0) (u 1) ∧ Acts T i z

noncomputable def familyCode (R : Space o → BinaryTest o) : Universe o :=
  binary (fun i z => ∃ u, Ordered z (u 0) (u 1) ∧ R i u)

include ho in
theorem slices (R : Space o → BinaryTest o) (i : Space o) :
    slice (familyCode R) i = R i := by
  funext u
  apply propext
  simp only [slice,familyCode,acts_binary ho]
  constructor
  · rintro ⟨z,h,v,w,t⟩
    have d := pair_inj.mp (h.symm.trans w)
    have e : u = v := by
      funext j
      fin_cases j
      · exact Subtype.ext d.1
      exact Subtype.ext d.2
    exact e.symm ▸ t
  exact fun t => ⟨couple ho (u 0) (u 1),rfl,u,rfl,t⟩

theorem Form.functional (a : J) : Form (I := I) (o := o) (fun _ y => Functional (y a)) := by
  unfold Functional
  apply Form.allObj
  apply Form.allObj
  apply Form.allObj
  exact Form.imp (Form.acts _ _ _) (Form.imp (Form.acts _ _ _) (Form.eq _ _))

theorem Form.isMap (a : J) : Form (I := I) (o := o) (fun _ y => IsMap (y a)) := by
  unfold IsMap
  apply Form.conj (Form.functional _)
  apply Form.allObj
  apply Form.exObj
  exact Form.acts _ _ _

theorem Family.slice (a : J) (i : I) :
    Family (o := o) (fun x y => Hierarchy.slice (y a) (x i)) := by
  unfold Family Hierarchy.slice
  apply Form.exObj
  exact Form.conj (Form.ordered _ _ _) (Form.acts _ _ _)

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.acts_binary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.codes_graph
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.slices
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Family.slice
