import LogicUnity.CrossRepo.JointPinsRankGraph

/-!
# A transportable comparison of two evaluations

A bounded code c represents a map on D. Read c at u, and read the
result at v. If that value is a level, the other code r must label
the pair (u,v) by a level strictly below t. The labels must respect
strict comparisons of the represented levels.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon
variable {ho : IsSuccPrelimit o} {a b : (horizon ho).Arrow}
variable {i j d g : Set.Iio o} {x y c : Space o}

def Entry (D c r x y : Space o) :=
  ∃ u v p w, objMem u D ∧ objMem v D ∧ read c u = p ∧ read p v = x ∧
    Ordered w u v ∧ read r w = y

def LowerLabels (L : Universe o) (D c r t : Space o) :=
  (∀ x y, belongs L x → Entry D c r x y → belongs L y ∧ objMem y t) ∧
  ∀ x y z w, belongs L x → belongs L z → Entry D c r x y → Entry D c r z w →
    objMem x z → objMem y w

theorem Form.entry (m n k u v : I) :
    Form (o := o) (J := J) (fun x _ => Entry (x m) (x n) (x k) (x u) (x v)) := by
  unfold Entry
  apply Form.exObj
  apply Form.exObj
  apply Form.exObj
  apply Form.exObj
  apply Form.conj (Form.member _ _)
  apply Form.conj (Form.member _ _)
  apply Form.conj (Form.value _ _ _)
  apply Form.conj (Form.value _ _ _)
  exact Form.conj (Form.ordered _ _ _) (Form.value _ _ _)

theorem Form.lowerLabels (l : J) (m n r t : I) :
    Form (o := o) (fun x y => LowerLabels (y l) (x m) (x n) (x r) (x t)) := by
  unfold LowerLabels
  apply Form.conj
  · apply Form.allObj
    apply Form.allObj
    apply Form.imp (Form.hold _ _)
    apply Form.imp (Form.entry _ _ _ _ _)
    exact Form.conj (Form.hold _ _) (Form.member _ _)
  apply Form.allObj
  apply Form.allObj
  apply Form.allObj
  apply Form.allObj
  apply Form.imp (Form.hold _ _)
  apply Form.imp (Form.hold _ _)
  apply Form.imp (Form.entry _ _ _ _ _)
  apply Form.imp (Form.entry _ _ _ _ _)
  exact Form.imp (Form.member _ _) (Form.member _ _)

variable {r : Space o} {f : Space o → Space o}

theorem Entry.label (m : (horizon ho).Represents d c f)
    {w : ReprSet d f → Set.Iio o}
    (p : ∀ s : Sample d f, read r (s.input ho) = levels o (w s.name))
    (e : Entry (levels o d) c r (levels o i) y) :
    ∃ t : ReprSet d f, t.val = i ∧ y = levels o (w t) := by
  obtain ⟨u,v,z,q,l,k,b,t,g,h⟩ := e
  have a : f u = z := (m _ l).symm.trans b
  let s : Sample d f := ⟨⟨u,l⟩,⟨v,k⟩,i,by rwa [a]⟩
  have e : q = s.input ho := Subtype.ext g
  exact ⟨s.name,rfl,h.symm.trans ((congrArg (read r) e).trans (p s))⟩

theorem Strong.labels (h : Strong a.val) (u : d < firstMove a)
    (m : (horizon ho).Represents d c f) :
    ∃ (j : Set.Iio o) (r : Space o),
      j < firstMove a ∧ objMem r (levels o (firstMove a)) ∧
      LowerLabels (hierarchy o) (levels o d) c r (levels o j) := by
  obtain ⟨j,w,r,l,mw,z,g,p⟩ := h.small_code u f
  refine ⟨j,r,l,g,?_,?_⟩
  · intro x y v t
    obtain ⟨i,rfl⟩ := in_hierarchy.mp v
    obtain ⟨k,_,rfl⟩ := t.label m p
    exact ⟨in_hierarchy.mpr ⟨_,rfl⟩,level_lt.mpr (z k)⟩
  intro x y x' y' v v' t t' b
  obtain ⟨i,rfl⟩ := in_hierarchy.mp v
  obtain ⟨i',rfl⟩ := in_hierarchy.mp v'
  obtain ⟨k,rfl,rfl⟩ := t.label m p
  obtain ⟨k',rfl,rfl⟩ := t'.label m p
  exact level_lt.mpr (mw (show k < k' from level_lt.mp b))

theorem Strong.transfer_labels (h : Strong a.val)
    (p : LowerLabels (hierarchy o) (levels o d) c r (levels o j)) :
    LowerLabels (hierarchy o) (levels o (Horizon.index a d)) (a.val c)
      (a.val r) (levels o (Horizon.index a j)) := by
  have w (i : Set.Iio o) : levels o (Horizon.index a i) = a.val (levels o i) := point_index a i
  rw [w,w j]
  exact (h.form (Form.lowerLabels () (0 : Fin 4) 1 2 3) ![levels o d,c,r,levels o j]).mp p

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.lowerLabels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.labels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.transfer_labels
