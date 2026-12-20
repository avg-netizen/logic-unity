import LogicUnity.CrossRepo.JointPinsWellorderPrimitives
import LogicUnity.CrossRepo.JointPinsWellorderSigma

/-!
# Restriction of a nonidentity elementary embedding

All bounded tests are visible in the pure membership language. A map
fixing every rank level fixes all lower sets by rank induction and
hence all sets at the next rank.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

variable {ι : Type} {R : (ι → Space o) → Prop}

theorem Visible.pass [Finite ι] (h : Visible R) (ho : IsSuccPrelimit o) :
    Visible (fun x : Fin 2 → Space o => (horizon ho).Pass R (x 0) (x 1)) := by
  obtain ⟨S,h,rfl⟩ := h
  refine ⟨fun L x => (horizon ho).Pass (S L) (x 0) (x 1),?_,rfl⟩
  intro I J a
  exact (h (I := I ⊕ Fin 2) a).pass ho (.inr 0) (.inr 1)

theorem visible (ho : IsSuccPrelimit o) (t : (horizon ho).Test R) : Visible R := by
  induction t with
  | point => exact fundamental_visible ho .point
  | member => exact fundamental_visible ho .member
  | value => exact fundamental_visible ho .value
  | same => exact fundamental_visible ho .same
  | fixes => exact fundamental_visible ho .fixes
  | pass _ ih => exact ih.pass ho

namespace Reflection

theorem transfer_obj (e : Reflection o) (x y : Space o) : objMem x y ↔ objMem (e.obj x) (e.obj y) :=
  e.transfer (Form.member (0 : Fin 2) 1) ![x,y] (Empty.elim : Empty → Universe o)

theorem transfer_class (e : Reflection o) (A : Universe o) (x : Space o) :
    belongs A x ↔ belongs (e.top A) (e.obj x) :=
  e.transfer (Form.hold () ()) (fun _ => x) (fun _ => A)

theorem fixed_hierarchy (e : Reflection o) : e.top (hierarchy o) = hierarchy o := by
  have h : Tower (e.top (hierarchy o)) :=
    (e.transfer (Form.tower ()) (Empty.elim : Empty → Space o) (fun _ => hierarchy o)).mp (tower o)
  exact class_ext (tower_unique h (tower o))

variable (ho : IsSuccPrelimit o) (e : Reflection o)

theorem on_visible (h : Visible R) (x : ι → Space o) : R x ↔ R (e.obj ∘ x) := by
  obtain ⟨S,h,rfl⟩ := h
  have f : Form (I := Empty ⊕ ι) (fun x y => S (y ()) (x ∘ .inr)) := h ()
  have t : S (hierarchy o) x ↔ S (e.top (hierarchy o)) (e.obj ∘ x) :=
    e.transfer f (Sum.elim Empty.elim x) (fun _ => hierarchy o)
  rw [fixed_hierarchy] at t
  exact t

theorem logical : (horizon ho).Logical (e.obj) :=
  fun t x => on_visible e (visible ho t) x

theorem fixes_objects (h : ∀ i, e.obj (levels o i) = levels o i) (x : Space o) :
    e.obj x = x := by
  let i : Set.Iio o := ⟨x.val.rank,mem_vonNeumann.mp x.prop⟩
  have s : objSub (e.obj x) (e.obj (levels o i)) :=
    (e.transfer (Form.sub (0 : Fin 2) 1) ![x,levels o i] (Empty.elim : Empty → Universe o)).mp
      ((sub_iff ..).mpr (subset_vonNeumann_self _))
  rw [h i] at s
  apply obj_ext
  intro y
  constructor
  · intro t
    have v : y.val.rank < x.val.rank := mem_vonNeumann.mp (s y t)
    exact (transfer_obj e y x).mpr (by rw [fixes_objects h y]; exact t)
  intro t
  have v : y.val.rank < x.val.rank := rank_lt_of_mem t
  have w := (transfer_obj e y x).mp t
  rwa [fixes_objects h y] at w
termination_by x.val.rank
decreasing_by all_goals exact v

def MovesSet (e : Reflection o) : Prop := ∃ A, e.top A ≠ A

theorem moves (h : MovesSet e) : (horizon ho).Moves (e.obj) := by
  by_contra t
  have s : ∀ i, e.obj (levels o i) = levels o i := fun i => by
    by_contra v
    exact t ⟨i,v⟩
  obtain ⟨A,d⟩ := h
  apply d
  apply class_ext
  intro x
  have u := transfer_class e A x
  rw [fixes_objects e s x] at u
  exact u.symm

def restriction (h : MovesSet e) : (horizon ho).Arrow := ⟨e.obj,logical ho e,moves ho e h⟩

end Reflection

variable (ho : IsSuccPrelimit o) (e : Elementary o)

theorem Visible.transfer (h : Visible R) (x : ι → Space o) : R x ↔ R (low e ∘ x) :=
  (Reflection.ofElementary e).on_visible h x

theorem logical : (horizon ho).Logical (low e) :=
  (Reflection.ofElementary e).logical ho

theorem fixes_objects (h : ∀ i, low e (levels o i) = levels o i) (x : Space o) :
    low e x = x := (Reflection.ofElementary e).fixes_objects h x

def MovesSet (e : Elementary o) : Prop := ∃ A, e A ≠ A

theorem moves (h : MovesSet e) : (horizon ho).Moves (low e) :=
  (Reflection.ofElementary e).moves ho h

def restriction (h : MovesSet e) : (horizon ho).Arrow :=
  (Reflection.ofElementary e).restriction ho h

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.visible
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.logical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.moves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.restriction
