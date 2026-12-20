import LogicUnity.CrossRepo.JointPinsRankRowLos
import LogicUnity.CrossRepo.JointPinsRankSampleBack

/-!
# One sample for order, exact preimages and both native languages

The image tests and the joint-pin tests each record both truth and
falsity. All row widths and list strides are allowed at once.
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

open GenLos SubtleOmega
local notation "Ft" => SubtleOmega.Fact
variable {d b : Set.Iio o}


variable [Nonempty (Set.Iio d)] [Nonempty (Set.Iio (Horizon.index a d))]
local notation "U" => Set.Iio d
local notation "V" => Set.Iio (Horizon.index a d)

open JointPins (E)

theorem row_cut (d : Set.Iio o) (m : ℕ) (x y : ℕ → Set.Iio d) :
    E m x y ↔ E m (Subtype.val ∘ x) (Subtype.val ∘ y) :=
  JointPins.E_initial (Subtype.strictMono_coe _) (fun a p l => ⟨⟨p,l.trans a.prop⟩,rfl⟩) m x y

theorem Strong.both_sample (h : Strong a.val) (F : Set (V)) (k : F.Countable) :
    ∃ s : V → U, (∀ x ∈ F, ∀ y ∈ F, x < y ↔ s x < s y) ∧
      (∀ i, under a d i ∈ F → s (under a d i) = i) ∧
      (∀ (xs : List (V)) m, (∀ x ∈ xs, x ∈ F) →
        (Ft (xs.map Subtype.val) m ↔ Ft (xs.map (fun x => (s x).val)) m)) ∧
      ∀ n (x y : ℕ → V), (∀ i ≤ n, x i ∈ F ∧ y i ∈ F) →
        (E n (Subtype.val ∘ x) (Subtype.val ∘ y) ↔
          E n (Subtype.val ∘ s ∘ x) (Subtype.val ∘ s ∘ y)) := by
  classical
  letI : Countable F := k.to_subtype
  let T := fun w : List F × ℕ =>
    {s : V → U | Ft ((w.1.map Subtype.val).map Subtype.val) w.2 ↔
      Ft ((w.1.map Subtype.val).map (fun p => (s p).val)) w.2}
  let R := Sum.elim T (RowLos.tests (h.pres d) (Subtype.val : F → V))
  have m (i) : (h.initial d).Large (R i) := by
    rcases i with p|p
    · exact h.signed_large (p.1.map Subtype.val) p.2
    exact RowLos.tests_ae (h.pres d) _ p
  obtain ⟨s,u,v,z⟩ := h.common_sample F k R m
  refine ⟨s,u,v,?_,?_⟩
  · intro xs n e
    obtain ⟨ys,rfl⟩ := ImageMover.lift_sub (p:=fun x => x ∈ F) xs e
    exact z (.inl (ys,n))
  intro n x y e
  have t : RowLos.Same (h.pres d) F s :=
    RowLos.of_tests (h.pres d) fun w => z (.inr w)
  exact (row_cut _ _ _ _).symm.trans ((RowLos.los (h.pres d) n x y).trans
    ((t n x y e).trans (row_cut d n (s ∘ x) (s ∘ y))))

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.row_cut
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.both_sample
