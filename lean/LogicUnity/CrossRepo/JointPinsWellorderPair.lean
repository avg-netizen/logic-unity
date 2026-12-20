import LogicUnity.CrossRepo.JointPinsWellorderSlots

/-!
# First-order definitions for ordered pairs and graph evaluation
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

variable {I J : Type}

def Two (a x y : Space o) := a.val = {x.val,y.val}
def Ordered (a x y : Space o) := a.val = pair x.val y.val
def Acts (A : Universe o) (x y : Space o) := pair x.val y.val ∈ A.val

theorem two_iff (a x y : Space o) :
    Two a x y ↔ ∀ z, objMem z a ↔ z = x ∨ z = y := by
  unfold Two
  constructor
  · intro h z
    unfold objMem
    rw [h,mem_pair]
    exact or_congr Subtype.val_inj Subtype.val_inj
  intro h
  apply ZFSet.ext
  intro z
  rw [mem_pair]
  constructor
  · intro t
    exact ((h ⟨z,lower (A := up a) t⟩).mp t).imp (congrArg Subtype.val) (congrArg Subtype.val)
  rintro (rfl|rfl)
  · exact (h x).mpr (.inl rfl)
  exact (h y).mpr (.inr rfl)

theorem ordered_iff (a x y : Space o) :
    Ordered a x y ↔ ∃ b c, Two b x x ∧ Two c x y ∧ Two a b c := by
  constructor
  · intro t
    have u : ({x.val} : ZFSet) ∈ a.val := t.symm ▸ mem_pair.mpr (.inl rfl)
    have v : ({x.val,y.val} : ZFSet) ∈ a.val := t.symm ▸ mem_pair.mpr (.inr rfl)
    refine ⟨⟨_,lower (A := up a) u⟩,⟨_,lower (A := up a) v⟩,?_,rfl,t⟩
    change ({x.val} : ZFSet) = {x.val,x.val}
    simp
  rintro ⟨b,c,h,k,w⟩
  unfold Two at *
  unfold Ordered
  rw [w,h,k]
  simp [pair]

theorem acts_iff (A : Universe o) (x y : Space o) :
    Acts A x y ↔ ∃ a, Ordered a x y ∧ belongs A a := by
  constructor
  · intro h
    exact ⟨⟨_,lower (A := A) h⟩,rfl,h⟩
  rintro ⟨a,h,t⟩
  unfold Acts
  unfold Ordered at h
  exact h ▸ (show a.val ∈ A.val from t)

theorem eval_iff (a x y : Space o) :
    Eval a x y ↔ ∃ b, Ordered b x y ∧ objMem b a := acts_iff (up a) x y

def Single (a x y : Space o) := Eval a x y ∧ ∀ z, Eval a x z → z = y

theorem read_iff (a x y : Space o) :
    read a x = y ↔ Single a x y ∨ (¬∃ z, Single a x z) ∧ x = y := by
  classical
  by_cases t : ∃! z, Eval a x z
  · obtain ⟨z,h,k⟩ := t
    rw [read_eq h k]
    exact ⟨fun d => .inl (d ▸ (show Single a x z from ⟨h,k⟩)),
      fun w => w.elim (fun p => p.2 z h) (fun p => (p.1 ⟨z,h,k⟩).elim)⟩
  have u : ¬∃ z, Single a x z := t
  rw [read,dif_neg t]
  exact ⟨fun d => .inr ⟨u,d⟩,fun w => w.elim (fun p => (u ⟨y,p⟩).elim) And.right⟩

namespace Form

theorem two (a i j : I) : Form (o := o) (J := J) (fun x _ => Two (x a) (x i) (x j)) := by
  simp only [two_iff]
  apply allObj
  exact iff (member _ _) (disj (eq _ _) (eq _ _))

theorem ordered (a i j : I) :
    Form (o := o) (J := J) (fun x _ => Ordered (x a) (x i) (x j)) := by
  simp only [ordered_iff]
  apply exObj
  apply exObj
  exact conj (two _ _ _) (conj (two _ _ _) (two _ _ _))

theorem acts (a : J) (i j : I) :
    Form (o := o) (fun x y => Acts (y a) (x i) (x j)) := by
  simp only [acts_iff]
  apply exObj
  exact conj (ordered _ _ _) (hold _ _)

theorem eval (a i j : I) :
    Form (o := o) (J := J) (fun x _ => Eval (x a) (x i) (x j)) := by
  simp only [eval_iff]
  apply exObj
  exact conj (ordered _ _ _) (member _ _)

theorem single (a i j : I) :
    Form (o := o) (J := J) (fun x _ => Single (x a) (x i) (x j)) := by
  unfold Single
  apply conj (eval _ _ _)
  apply allObj
  exact imp (eval _ _ _) (eq _ _)

theorem value (a i j : I) :
    Form (o := o) (J := J) (fun x _ => read (x a) (x i) = x j) := by
  simp only [read_iff]
  apply disj (single _ _ _)
  apply conj _ (eq _ _)
  apply neg
  apply exObj
  exact single _ _ _

end Form

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.ordered_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.read_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.acts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.value
