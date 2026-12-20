import LogicUnity.CrossRepo.JointPinsWellorderHierarchy
import LogicUnity.CrossRepo.JointPinsWellorderUpper

/-!
# The pure membership language on V of the next rank
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

abbrev Universe (o : Ordinal.{u}) := Space (succ o)

inductive MembershipSymbol : ℕ → Type where
  | member : MembershipSymbol 2

abbrev membership : Language := ⟨fun _ => Empty,MembershipSymbol⟩

instance structureOn (o : Ordinal.{u}) : membership.Structure (Universe o) where
  funMap f _ := Empty.elim f
  RelMap s x := match s with
    | .member => (x 0).val ∈ (x 1).val

abbrev Elementary (o : Ordinal.{u}) := Universe o ↪ₑ[membership] Universe o

def up (x : Space o) : Universe o :=
  ⟨x.val,vonNeumann_subset_of_le (le_succ _) x.prop⟩

noncomputable def whole (o : Ordinal.{u}) : Universe o := ⟨V_ o,vonNeumann_mem_of_lt (lt_succ _)⟩

def objMem (x y : Space o) : Prop := x.val ∈ y.val
def belongs (A : Universe o) (x : Space o) : Prop := x.val ∈ A.val

theorem lower {x : ZFSet.{u}} {A : Universe o} (t : x ∈ A.val) : x ∈ V_ o :=
  mem_vonNeumann.mpr ((rank_lt_of_mem t).trans_le (le_of_lt_succ (mem_vonNeumann.mp A.prop)))

theorem objects (x : Universe o) : (∃ y : Universe o, x.val ∈ y.val) ↔ ∃ a, up a = x := by
  constructor
  · rintro ⟨y,t⟩
    exact ⟨⟨x.val,lower t⟩,rfl⟩
  rintro ⟨a,rfl⟩
  exact ⟨whole o,a.prop⟩

theorem class_ext {A B : Universe o} (h : ∀ x, belongs A x ↔ belongs B x) : A = B := by
  apply Subtype.ext
  apply ZFSet.ext
  intro x
  exact ⟨fun t => (h ⟨x,lower t⟩).mp t,fun t => (h ⟨x,lower t⟩).mpr t⟩

theorem obj_ext {a b : Space o} (h : ∀ x, objMem x a ↔ objMem x b) : a = b :=
  Subtype.ext (congrArg (fun x : Universe o => x.val) (class_ext (A := up a) (B := up b) h))

noncomputable def collect (P : Space o → Prop) : Universe o := by
  refine ⟨ZFSet.range (fun x : Subtype P => x.val.val),mem_vonNeumann.mpr ?_⟩
  apply lt_succ_of_le
  apply rank_le_iff.mpr
  intro z hz
  obtain ⟨x,rfl⟩ := mem_range.mp hz
  exact mem_vonNeumann.mp x.val.prop

theorem collected {P : Space o → Prop} {x : Space o} : belongs (collect P) x ↔ P x := by
  unfold belongs collect
  simp only [mem_range]
  constructor
  · rintro ⟨y,t⟩
    exact (show y.val = x from Subtype.ext t) ▸ y.prop
  exact fun h => ⟨⟨x,h⟩,rfl⟩

variable (e : Elementary o)

theorem transfer_mem (x y : Universe o) : x.val ∈ y.val ↔ (e x).val ∈ (e y).val :=
  (e.map_rel (.member) ![x,y]).symm

def low (x : Space o) : Space o :=
  ⟨(e (up x)).val,lower ((transfer_mem e (up x) (whole o)).mp x.prop)⟩

theorem low_up (x : Space o) : up (low e x) = e (up x) := rfl

theorem transfer_obj (x y : Space o) : objMem x y ↔ objMem (low e x) (low e y) :=
  transfer_mem e (up x) (up y)

theorem transfer_class (A : Universe o) (x : Space o) :
    belongs A x ↔ belongs (e A) (low e x) := transfer_mem e (up x) A

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.objects
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.collected
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.transfer_obj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.transfer_class
