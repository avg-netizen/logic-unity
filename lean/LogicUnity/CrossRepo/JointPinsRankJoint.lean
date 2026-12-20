import LogicUnity.CrossRepo.JointPinsRankBoth
import LogicUnity.CrossRepo.JointPinsRankMover
import LogicUnity.CrossRepo.JointPinsOrbit

/-!
# A genuine rank embedding is also a joint-pin mover

Both signs are preserved. The same bounded pullback handles the
image facts together with every joint-pin row.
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


open JointPins (E Mover)
local notation "j" => Horizon.index a

theorem Strong.both_bounded (h : Strong a.val) (F : Set (Set.Iio o))
    (k : F.Countable) (u : BddAbove F) :
    ∃ r : Set.Iio o → Set.Iio o,
      (∀ x ∈ F, ∀ y ∈ F, x < y ↔ r x < r y) ∧
      (∀ i, j i ∈ F → r (j i) = i) ∧
      Both F r := by
  obtain ⟨b,u⟩ := u
  let d : Set.Iio o := ⟨succ b.val,ho.succ_lt b.prop⟩
  have t : b < d := lt_succ b.val
  have f : b < j d := t.trans_le (Horizon.index_strict a).le_apply
  letI : Nonempty (Set.Iio d) := ⟨b,t⟩
  letI : Nonempty (Set.Iio (j d)) := ⟨b,f⟩
  obtain ⟨r,v,w,_,z⟩ := h.both_diagram (d:=d) F k (fun _ p => (u p).trans_lt f)
  exact ⟨r,v,w,z⟩

theorem Strong.both_back (h : Strong a.val) (F : Finset (Set.Iio o)) :
    ∃ r, FactLogic.Elementary.Copy (j) F r ∧ Both F r := by
  haveI : Nonempty (Set.Iio o) := ⟨κ⟩
  obtain ⟨r,v,w,z⟩ := h.both_bounded F F.countable_toSet (F.finite_toSet.bddAbove)
  exact ⟨r,⟨fun x b y c => (v _ b _ c).symm,w,fun xs m u => (z.image xs m u).symm⟩,z⟩

theorem Strong.both_below (h : Strong a.val) (b : Set.Iio o) (F : Finset (Set.Iio o))
    (l : ∀ p ∈ F, p < j b) :
    ∃ r, FactLogic.Elementary.Copy (j) F r ∧ Both F r ∧ ∀ p ∈ F, r p < b := by
  obtain ⟨r,m,v⟩ := h.both_back (insert (j b) F)
  have s := Finset.subset_insert (j b) F
  refine ⟨r,⟨fun x l y t => m.lt x (s l) y (s t),
    fun _ l => m.pin _ (s l),fun xs k l => m.signed _ _ (fun x t => s (l x t))⟩,
    ⟨fun _ _ y => v.image _ _ (fun _ t => s (y _ t)),fun _ _ _ y =>
      v.rows _ _ _ (fun i t => ⟨s (y i t).1,s (y i t).2⟩)⟩,?_⟩
  intro p u
  have e := Finset.mem_insert_self (j b) F
  exact ((m.lt _ (s u) _ e).mpr (l _ u)).trans_eq (m.pin _ e)

theorem Strong.rows (h : Strong a.val) (n : ℕ) (x y : ℕ → Set.Iio o) :
    E n x y ↔ E n ((j) ∘ x) ((j) ∘ y) := by
  let L := RowLos.pairList n ((j) ∘ x) ((j) ∘ y)
  obtain ⟨r,m,v⟩ := h.both_back L.toFinset
  have b (i) (t : i ≤ n) : j (x i) ∈ L ∧ j (y i) ∈ L :=
    RowLos.entries (n:=n) (x:=(j) ∘ x) (y:=(j) ∘ y) (List.Subset.refl _) i t
  have l (i) (t : i ≤ n) := List.mem_toFinset.mpr (b i t).1
  have u (i) (t : i ≤ n) := List.mem_toFinset.mpr (b i t).2
  have e := v.rows n ((j) ∘ x) ((j) ∘ y) (fun i t => ⟨l i t,u i t⟩)
  exact ⟨fun w => e.mpr (w.congr (fun i t => (m.pin _ (l i t)).symm)
    (fun i t => (m.pin _ (u i t)).symm)),fun w => (e.mp w).congr
      (fun i t => m.pin _ (l i t)) (fun i t => m.pin _ (u i t))⟩

theorem Strong.jointMover (h : Strong a.val) : Mover (j) κ where
  mono := Horizon.index_strict a
  fix := fun _ => earlier a
  moves := first_lt a
  keep := fun n x y => (h.rows n x y).mp
  back c F l := by
    obtain ⟨r,m,z,u⟩ := h.both_below c F l
    exact ⟨r,fun p x q y => (m.lt p x q y).mpr,m.pin,u,
      fun n x y t w => (z.rows n x y w).mp t⟩

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.both_bounded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.both_back
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.both_below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.rows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.jointMover
