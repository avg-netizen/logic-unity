import LogicUnity.CrossRepo.JointPinsRankDiagram
import LogicUnity.CrossRepo.RealizeElementaryBack

/-!
# Every strong arrow acts as a native image mover

No ambient cofinality is required. Insert a prescribed bound in the
test and choose an auxiliary successor cut above that whole diagram.
This gives signed pullback for all bounded countable sets and both
directions of the native fact relation for every list.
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

open ImageMover
local notation "j" => Horizon.index a

theorem Strong.bounded_back (h : Strong a.val) (F : Set (Set.Iio o))
    (k : F.Countable) (u : BddAbove F) :
    ∃ r : Set.Iio o → Set.Iio o,
      (∀ x ∈ F, ∀ y ∈ F, x < y ↔ r x < r y) ∧
      (∀ i, j i ∈ F → r (j i) = i) ∧
      ∀ xs m, (∀ x ∈ xs, x ∈ F) → (Ft xs m ↔ Ft (xs.map r) m) := by
  obtain ⟨b,u⟩ := u
  let d : Set.Iio o := ⟨succ b.val,ho.succ_lt b.prop⟩
  have t : b < d := lt_succ b.val
  have f : b < j d := t.trans_le (Horizon.index_strict a).le_apply
  letI : Nonempty (Set.Iio d) := ⟨b,t⟩
  letI : Nonempty (Set.Iio (j d)) := ⟨b,f⟩
  obtain ⟨r,v,w,_,z⟩ := h.pull_diagram (d:=d) F k (fun _ p => (u p).trans_lt f)
  exact ⟨r,v,w,z⟩

theorem Strong.back (h : Strong a.val) (F : Finset (Set.Iio o)) :
    ∃ r, FactLogic.Elementary.Copy (j) F r := by
  haveI : Nonempty (Set.Iio o) := ⟨κ⟩
  obtain ⟨r,v,w,z⟩ := h.bounded_back F F.countable_toSet (F.finite_toSet.bddAbove)
  exact ⟨r,fun x b y c => (v _ b _ c).symm,w,fun xs m u => (z xs m u).symm⟩

theorem Strong.back_below (h : Strong a.val) (b : Set.Iio o) (F : Finset (Set.Iio o))
    (u : ∀ x ∈ F, x < j b) :
    ∃ r, FactLogic.Elementary.Copy (j) F r ∧ ∀ y ∈ F, r y < b := by
  classical
  obtain ⟨r,m⟩ := h.back (insert (j b) F)
  have s := Finset.subset_insert (j b) F
  refine ⟨r,⟨fun x l y t => m.lt x (s l) y (s t),
    fun _ l => m.pin _ (s l),fun xs k l => m.signed _ _ (fun x t => s (l x t))⟩,?_⟩
  intro y l
  have v := Finset.mem_insert_self (j b) F
  exact ((m.lt _ (s l) _ v).mpr (u _ l)).trans_eq (m.pin _ v)

theorem Strong.facts (h : Strong a.val) (xs : List (Set.Iio o)) (k : ℕ) :
    Ft (xs.map (j)) k ↔ Ft xs k := by
  classical
  obtain ⟨r,m⟩ := h.back (xs.map (j)).toFinset
  have e : (xs.map (j)).map r = xs := by
    rw [List.map_map]
    exact List.map_congr_left (g:=id)
      (fun _ t => m.pin _ (List.mem_toFinset.mpr (List.mem_map_of_mem t))) |>.trans (List.map_id _)
  have u := m.signed (xs.map (j)) k (fun _ t => List.mem_toFinset.mpr t)
  rwa [e,iff_comm] at u

theorem Strong.imageMover (h : Strong a.val) : MoverI (j) κ where
  mono := Horizon.index_strict a
  fix := fun _ => earlier a
  moves := first_lt a
  back c F l := by
    obtain ⟨r,m,u⟩ := h.back_below c F l
    exact ⟨r,fun p x q y => (m.lt p x q y).mpr,m.pin,u,
      fun xs k t w => (m.signed xs k w).mpr t⟩


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.bounded_back
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.back
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.back_below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.facts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.imageMover
