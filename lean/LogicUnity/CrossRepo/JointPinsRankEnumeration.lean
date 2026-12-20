import LogicUnity.CrossRepo.JointPinsRankVariation

/-!
# Enumerating a bounded rank by ordinal labels

Below a critical point there are enough ordinal labels for all objects
in a single lower rank. The assertion of being such a list is preserved
by every strong arrow.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon LaverFBridge
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "Ar" => Self ho
variable {d b : Set.Iio o} {u v : Self ho} {c x : Space o}

def Lists (L : Universe o) (y r c : Space o) :=
  (∀ t, belongs L t → objMem t y → ∃ z, objMem z r ∧ read c t = z) ∧
  ∀ z, objMem z r → ∃ t, belongs L t ∧ objMem t y ∧ read c t = z

theorem Form.lists (l : J) (y r c : I) :
    Form (o:=o) (fun v L => Lists (L l) (v y) (v r) (v c)) := by
  unfold Lists
  apply Form.conj
  · apply Form.allObj
    apply Form.imp (Form.hold _ _)
    apply Form.imp (Form.member _ _)
    apply Form.exObj
    exact Form.conj (Form.member _ _) (Form.value _ _ _)
  apply Form.allObj
  apply Form.imp (Form.member _ _)
  apply Form.exObj
  exact Form.conj (Form.hold _ _) (Form.conj (Form.member _ _) (Form.value _ _ _))

def Names (b d : O) (c : Space o) :=
  Lists (hierarchy o) (levels o b) (levels o d) c

theorem Names.move (h : Names b d c) (u : Ar) :
    Names ((A).act u b) ((A).act u d) (u.val.val c) := by
  have m := (Strong.form u.prop (Form.lists () (0 : Fin 3) 1 2) ![levels o b,levels o d,c]).mp h
  unfold Names
  rw [show levels o ((A).act u b) = u.val.val (levels o b) from point_index u.val b,
    show levels o ((A).act u d) = u.val.val (levels o d) from point_index u.val d]
  exact m

theorem Names.bound (h : Names b d c) (i : Set.Iio b) :
    objMem (read c (ground b i)) (levels o d) := by
  obtain ⟨_,p,e⟩ := h.1 (ground b i) (in_hierarchy.mpr ⟨_,rfl⟩) (level_lt.mpr i.prop)
  exact e.symm ▸ p

theorem Names.hit (h : Names b d c) (p : objMem x (levels o d)) :
    ∃ i : Set.Iio b, read c (ground b i) = x := by
  obtain ⟨t,l,m,e⟩ := h.2 x p
  obtain ⟨i,rfl⟩ := (ground_mem b t).mp ⟨m,l⟩
  exact ⟨i,e⟩

theorem names_of_crit (u : Ar) (h : d < (A).crit u) (p : 0 < d.val) :
    ∃ c, Names ((A).crit u) d c := by
  classical
  let k := firstMove u.val
  let zero : O := ⟨0,p.trans d.prop⟩
  letI : Nonempty (Set.Iio k) := ⟨⟨zero,lt_trans (show zero < d from p) h⟩⟩
  letI : Nonempty (Cut d) := ⟨⟨levels o zero,level_lt.mpr (show zero < d from p)⟩⟩
  have l : Nonempty (Cut d ↪ Set.Iio k) := by
    rcases Function.Embedding.total (Cut d) (Set.Iio k) with l|l
    · exact l
    obtain ⟨e⟩ := l
    exact (Strong.no_surjection (a:=u.val) u.prop h _
      (Function.invFun_surjective e.injective)).elim
  obtain ⟨e⟩ := l
  let f := Function.invFun e
  let F := fun t => (f (Function.invFun (ground k) t)).val
  obtain ⟨c,r⟩ := graph_code ho k d F (fun _ _ => (f (Function.invFun (ground k) _)).prop)
  have t (i : Set.Iio k) : read c (ground k i) = (f i).val := by
    refine (r (ground k i) (level_lt.mpr i.prop)).trans ?_
    exact congrArg (fun j => (f j).val) (Function.leftInverse_invFun (ground k).injective i)
  refine ⟨c,?_,?_⟩
  · intro y l m
    obtain ⟨i,rfl⟩ := (ground_mem k y).mp ⟨m,l⟩
    exact ⟨_,(f i).prop,t i⟩
  intro z w
  obtain ⟨i,rfl'⟩ := Function.invFun_surjective e.injective (⟨z,w⟩ : Cut d)
  exact ⟨ground k i,in_hierarchy.mpr ⟨_,rfl⟩,level_lt.mpr i.prop,
    (t i).trans (congrArg Subtype.val rfl')⟩

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.lists
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Names.move
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Names.bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Names.hit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.names_of_crit
