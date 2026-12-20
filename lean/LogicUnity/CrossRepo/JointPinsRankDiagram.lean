import LogicUnity.CrossRepo.JointPinsRankSampleBack
import LogicUnity.CrossRepo.ImageMoverShift

/-!
# Simultaneous signed pullback of a bounded countable diagram

All finite lists on a countable set, at every stride, are tested on
one and the same sample. The reflection fixes preimages exactly.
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

theorem Strong.pull_diagram (h : Strong a.val) (F : Set (Set.Iio o)) (k : F.Countable)
    (l : ∀ x ∈ F, x < Horizon.index a d) :
    ∃ r : Set.Iio o → Set.Iio o,
      (∀ x ∈ F, ∀ y ∈ F, x < y ↔ r x < r y) ∧
      (∀ i, Horizon.index a i ∈ F → r (Horizon.index a i) = i) ∧
      (∀ y, r y < d) ∧
      ∀ xs m, (∀ x ∈ xs, x ∈ F) → (Ft xs m ↔ Ft (xs.map r) m) := by
  classical
  letI : Countable F := k.to_subtype
  let g : Set.Iio o → V := fun x =>
    if u : x < Horizon.index a d then ⟨x,u⟩ else Classical.arbitrary _
  have dec (x) (w : x < Horizon.index a d) : g x = ⟨x,w⟩ := dif_pos w
  have fg (x) (t : x ∈ F) : (g x).val = x := congrArg Subtype.val (dec x (l x t))
  let T := fun w : List F × ℕ =>
    {s : V → U | Ft (w.1.map Subtype.val) w.2 ↔
      Ft (w.1.map (fun x => (s (g x.val)).val)) w.2}
  have m (w : List F × ℕ) : (h.initial d).Large (T w) := by
    have e := h.signed_large ((w.1.map Subtype.val).map g) w.2
    have p : (fun t : F => (g t.val).val) = Subtype.val := funext fun x => fg _ x.prop
    simp only [List.map_map,Function.comp_def,p] at e
    exact e
  obtain ⟨s,u,p,t⟩ := h.common_sample _ (k.image g) T m
  let r : Set.Iio o → Set.Iio o := fun y => (s (g y)).val
  refine ⟨r,?_,?_,fun _ => (s _).prop,?_⟩
  · intro x hx y hy
    have w : (g x).val < (g y).val ↔ r x < r y :=
      u _ (Set.mem_image_of_mem g hx) _ (Set.mem_image_of_mem g hy)
    rwa [fg _ hx,fg _ hy] at w
  · intro i b
    let j : U := ⟨i,(Horizon.index_strict a).lt_iff_lt.mp (l _ b)⟩
    have e : g (Horizon.index a i) = under a d j := dec _ (l _ b)
    have w := p j ⟨_,b,e⟩
    change (s (g (Horizon.index a i))).val = _
    rw [e,w]
  intro xs n b
  obtain ⟨ys,rfl⟩ := ImageMover.lift_sub (p:=fun x => x ∈ F) xs b
  rw [List.map_map]
  exact t (ys,n)


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.pull_diagram
