import LogicUnity.CrossRepo.RoadFootOrder
/-!
# Where termination enters when a rank order is checked

`order_iff` assumes that all runs end. Here this is replaced by a condition on the proposed order alone.

* **`order_of_checks`**: if `le` is transitive, every step goes strictly down, nothing is left out, and there is no infinite descent in the strict part of `le`, then all runs end and `le` is the order of the ranks.
* **`checks_of_order`**: nothing is lost: if all runs end and `le` is the order of the ranks, all these conditions hold.
-/
namespace LogicUnity.CrossRepo.RoadFootOrderEnds
open Ordinal

variable {α : Type} {Rel : α → α → Prop} {le : α → α → Prop}

theorem ends (down : ∀ y x, Rel y x → ¬ le x y) (wf : WellFounded fun y x => ¬ le x y) : WellFounded Rel :=
  Subrelation.wf (fun {y x} hy => down y x hy) wf

theorem order_of_checks (tr : ∀ x y z, le x y → le y z → le x z) (down : ∀ y x, Rel y x → ¬ le x y)
    (all : ∀ z x, ¬ le x z → ∃ y, Rel y x ∧ le z y) (wf : WellFounded fun y x => ¬ le x y) :
    ∃ _ : IsWellFounded α Rel, ∀ x y, le x y ↔ IsWellFounded.rank Rel x ≤ IsWellFounded.rank Rel y := by
  haveI : IsWellFounded α Rel := ⟨ends down wf⟩
  exact ⟨this, (RoadFootOrder.order_iff Rel le tr).2 ⟨down, all⟩⟩

theorem checks_of_order [IsWellFounded α Rel] (H : ∀ x y, le x y ↔ IsWellFounded.rank Rel x ≤ IsWellFounded.rank Rel y) :
    (∀ x y, le x y ∨ le y x) ∧ (∀ x y z, le x y → le y z → le x z) ∧ (∀ y x, Rel y x → ¬ le x y) ∧
      (∀ z x, ¬ le x z → ∃ y, Rel y x ∧ le z y) ∧ WellFounded fun y x => ¬ le x y := by
  have tr : ∀ x y z, le x y → le y z → le x z := fun x y z h1 h2 => (H _ _).2 (((H _ _).1 h1).trans ((H _ _).1 h2))
  have h := (RoadFootOrder.order_iff Rel le tr).1 H
  refine ⟨fun x y => ?_, tr, h.1, h.2, ?_⟩
  · simp only [H]; exact le_total _ _
  · refine Subrelation.wf (fun {y x} hy => ?_) (InvImage.wf (IsWellFounded.rank Rel) lt_wf)
    rw [H, not_le] at hy; exact hy

#print axioms order_of_checks
#print axioms checks_of_order
end LogicUnity.CrossRepo.RoadFootOrderEnds
