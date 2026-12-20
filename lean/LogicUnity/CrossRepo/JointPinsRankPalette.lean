import LogicUnity.CrossRepo.JointPinsRankFixedPeak

/-!
# The coloring condition expressed in pure rank tests

Quantify over injections of a coded set into itself and over all
colors in that set. A sequence is read at the fixed natural labels.
Any bounded representative with those readings must give the color.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace Coloring

def CopyOn (d g : Space o) :=
  (∀ x, objMem x d → ∃ y, objMem y d ∧ read g x = y) ∧
  ∀ x y, objMem x d → objMem y d → read g x = read g y → x = y

def Palette (L : Universe o) (d w c b : Space o) :=
  ∀ g, CopyOn d g → ∀ y, objMem y d →
    ∃ t, (∀ i, belongs L i → objMem i w → ∃ x, objMem x d ∧ read t i = read g x) ∧
      ∀ r, objMem r b →
        (∀ i, belongs L i → objMem i w → read t i = read r i) → read c r = y

theorem compare_read (a b i k : I) :
    Form (o:=o) (J:=J) (fun x _ => read (x a) (x i) = read (x b) (x k)) := by
  have h : Form (o:=o) (J:=J)
      (fun x _ => ∃ y, read (x a) (x i) = y ∧ read (x b) (x k) = y) := by
    apply Form.exObj
    exact Form.conj (Form.value _ _ _) (Form.value _ _ _)
  exact h.congr fun _ _ => by simp [eq_comm]

theorem copy_form (d g : I) : Form (o:=o) (J:=J) (fun x _ => CopyOn (x d) (x g)) := by
  unfold CopyOn
  apply Form.conj
  · apply Form.allObj
    apply Form.imp (Form.member _ _)
    apply Form.exObj
    exact Form.conj (Form.member _ _) (Form.value _ _ _)
  apply Form.allObj
  apply Form.allObj
  apply Form.imp (Form.member _ _)
  apply Form.imp (Form.member _ _)
  exact Form.imp (compare_read _ _ _ _) (Form.eq _ _)

theorem palette_form (l : J) (d w c b : I) :
    Form (o:=o) (fun x y => Palette (y l) (x d) (x w) (x c) (x b)) := by
  unfold Palette
  apply Form.allObj
  apply Form.imp (copy_form _ _)
  apply Form.allObj
  apply Form.imp (Form.member _ _)
  apply Form.exObj
  apply Form.conj
  · apply Form.allObj
    apply Form.imp (Form.hold _ _)
    apply Form.imp (Form.member _ _)
    apply Form.exObj
    exact Form.conj (Form.member _ _) (compare_read _ _ _ _)
  apply Form.allObj
  apply Form.imp (Form.member _ _)
  apply Form.imp _ (Form.value _ _ _)
  apply Form.allObj
  apply Form.imp (Form.hold _ _)
  exact Form.imp (Form.member _ _) (Form.agree _ _ _)

theorem map_palette {f : Space o → Space o} (h : Strong f) {d w c b : Space o}
    (m : Palette (hierarchy o) d w c b) :
    Palette (hierarchy o) (f d) (f w) (f c) (f b) :=
  (h.form (palette_form () (0 : Fin 4) 1 2 3) ![d,w,c,b]).mp m

end Coloring

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Coloring.copy_form
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Coloring.palette_form
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Coloring.map_palette
