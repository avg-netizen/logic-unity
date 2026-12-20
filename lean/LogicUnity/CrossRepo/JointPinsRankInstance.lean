import LogicUnity.CrossRepo.JointPinsRankFrame

/-!
# Pulling finite tests through the code of a countable sample

Represent an evaluation of a test by one bounded subset of the
space of graph codes. Its image accepts exactly the same test with
moved parameters.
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

theorem Strong.image_before (h : Strong a.val) [Finite I] (d : Set.Iio o)
    (R : (I → Space o) → (Unit → Universe o) → Space o → Prop)
    (f : Form (I:= I ⊕ Unit) (fun x L => R (x ∘ .inl) L (x (.inr ()))))
    (v : I → Space o) {y : Space o} (l : objMem y (a.val (levels o d))) :
    objMem y (a.val (before d (R v (fun _ => hierarchy o)))) ↔
      R (a.val ∘ v) (fun _ => hierarchy o) y := by
  have s : Form (I:= I ⊕ Fin 2) (fun x L => ∀ z, objMem z (x (.inr 0)) →
      (objMem z (x (.inr 1)) ↔ R (x ∘ .inl) L z)) := by
    apply Form.allObj
    apply Form.imp (Form.member _ _)
    apply Form.iff (Form.member _ _)
    exact f.rename (Sum.map Sum.inl id) id
  let B := before d (R v (fun _ => hierarchy o))
  have t : ∀ z, objMem z (levels o d) →
      (objMem z B ↔ R v (fun _ => hierarchy o) z) :=
    fun _ u => mem_before.trans (and_iff_right u)
  exact (h.form s (Sum.elim v ![levels o d,B])).mp t y l

theorem Strong.frame_mem (h : Strong a.val) (d : Set.Iio o) {y : Space o}
    (l : objMem y (a.val (levels o d))) (c : Frame o P) (t : P → Space o)
    (e : ∀ p, a.val (t p) = t p) :
    objMem y (a.val (before d (fun x => c.Holds id (read x ∘ t)))) ↔
      c.Holds a.val (read y ∘ t) := by
  let v := Sum.elim id t ∘ c.arg
  have u : (fun x => c.Holds id (read x ∘ t)) = c.Check v (fun _ => hierarchy o) :=
    funext fun x => propext (c.checked id t x).symm
  have w : a.val ∘ v = Sum.elim a.val t ∘ c.arg := by
    funext i
    simp only [v,Function.comp_apply]
    cases c.arg i
    · rfl
    exact e _
  rw [u,h.image_before d c.Check (c.check_form Sum.inl (Sum.inr ())) v l,w]
  exact c.checked ..

def Frame.Support (c : Frame o P) : Set P :=
  {p | ∃ i, c.arg i = .inr p}

theorem Frame.finite_support (c : Frame o P) : c.Support.Finite :=
  (Set.finite_range c.arg).preimage (f:=Sum.inr) (fun _ _ _ _ t => Sum.inr.inj t)

theorem Frame.agree (c : Frame o P) {x y : P → Space o}
    (w : ∀ p ∈ c.Support, x p = y p) (f : Space o → Space o) :
    c.Holds f x ↔ c.Holds f y := by
  have r : Sum.elim f x ∘ c.arg = Sum.elim f y ∘ c.arg := by
    funext i
    simp only [Function.comp_apply]
    cases e : c.arg i with
    | inl => rfl
    | inr p => exact w p ⟨i,e⟩
  unfold Holds
  rw [r]


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.image_before
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.frame_mem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Frame.finite_support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Frame.agree
