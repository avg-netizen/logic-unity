import LogicUnity.CrossRepo.JointPinsRankUnion

/-!
# Pullback of both signed diagrams on the same positions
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

structure Both (F : Set (Set.Iio o)) (r : Set.Iio o → Set.Iio o) : Prop where
  image : ∀ xs m, (∀ x ∈ xs, x ∈ F) → (Ft xs m ↔ Ft (xs.map r) m)
  rows : ∀ n (x y : ℕ → Set.Iio o), (∀ i ≤ n, x i ∈ F ∧ y i ∈ F) →
    (E n x y ↔ E n (r ∘ x) (r ∘ y))

theorem Strong.both_diagram (h : Strong a.val) (F : Set (Set.Iio o)) (k : F.Countable)
    (l : ∀ x ∈ F, x < Horizon.index a d) :
    ∃ r : Set.Iio o → Set.Iio o,
      (∀ x ∈ F, ∀ y ∈ F, x < y ↔ r x < r y) ∧
      (∀ i, Horizon.index a i ∈ F → r (Horizon.index a i) = i) ∧
      (∀ y, r y < d) ∧
      Both F r := by
  classical
  let g : Set.Iio o → V := fun x =>
    if u : x < Horizon.index a d then ⟨x,u⟩ else Classical.arbitrary _
  have dec (x) (w : x < Horizon.index a d) : g x = ⟨x,w⟩ := dif_pos w
  have fg (x) (t : x ∈ F) : (g x).val = x := congrArg Subtype.val (dec x (l x t))
  obtain ⟨s,u,p,t,z⟩ := h.both_sample _ (k.image g)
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
  constructor
  · intro xs n m
    have y := t (xs.map g) n (fun x v => by
      obtain ⟨w,i,rfl⟩ := List.mem_map.mp v
      exact Set.mem_image_of_mem _ (m _ i))
    have e : (xs.map g).map Subtype.val = xs := by
      rw [List.map_map]
      exact (List.map_congr_left (g:=id) (fun x i => fg _ (m _ i))).trans (List.map_id _)
    rw [e,List.map_map] at y
    exact y
  intro n x y m
  have e := z n (g ∘ x) (g ∘ y) fun i b =>
    ⟨Set.mem_image_of_mem _ (m i b).1,Set.mem_image_of_mem _ (m i b).2⟩
  exact ⟨fun v => e.mp (v.congr (fun i b => (fg _ (m i b).1).symm)
    (fun i b => (fg _ (m i b).2).symm)),
    fun w => (e.mpr w).congr (fun i b => fg _ (m i b).1) (fun i b => fg _ (m i b).2)⟩

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.both_diagram
