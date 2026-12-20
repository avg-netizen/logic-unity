import LogicUnity.CrossRepo.JointPinsRankSamples

/-!
# Uniformly bounded sequence codes for arbitrary natural labels

The same rank bound works for finite tuples and sequences of all
natural numbers.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon SubtleOmega
variable {ho : IsSuccPrelimit o} {a : (horizon ho).Arrow}

namespace Carrier

theorem label_code (h : Strong a.val) (d : Space o) (l : I → Space o)
    (k : Function.Injective l) (lSmall : ∀ i, objMem (l i) (levels o h.omegaIndex)) :
    ∃ b : Set.Iio o, ∀ x : I → Space o, (∀ i, objMem (x i) d) →
      ∃ c, objMem c (levels o b) ∧ ∀ i, read c (l i) = x i := by
  let p := max ω d.val.rank
  have w : p < o := max_lt h.omegaIndex.prop (mem_vonNeumann.mp d.prop)
  let b : Set.Iio o := ⟨_,ho.succ_lt (ho.succ_lt (ho.succ_lt (ho.succ_lt w)))⟩
  refine ⟨b,fun x z => ?_⟩
  let A := ZFSet.range fun i => pair (l i).val (x i).val
  have r : A.rank ≤ succ (succ (succ p)) := by
    refine rank_le_iff.mpr fun y m => ?_
    obtain ⟨i,rfl⟩ := mem_range.mp m
    have l' : (l i).val.rank ≤ p := (rank_lt.mp (lSmall i)).le.trans (le_max_left ..)
    have r' : (x i).val.rank ≤ p := (rank_lt_of_mem (z i)).le.trans (le_max_right ..)
    exact (pair_bound l' r').trans_lt (lt_succ _)
  have m : A.rank < b.val := r.trans_lt (lt_succ _)
  refine ⟨⟨A,mem_vonNeumann.mpr (m.trans b.prop)⟩,rank_lt.mpr m,fun i => ?_⟩
  refine read_eq ?_ ?_
  · unfold Eval
    change pair (l i).val (x i).val ∈ ZFSet.range (fun i => pair (l i).val (x i).val)
    exact mem_range.mpr ⟨i,rfl⟩
  intro y hy
  change pair (l i).val y.val ∈ ZFSet.range (fun i => pair (l i).val (x i).val) at hy
  obtain ⟨j,t⟩ := mem_range.mp hy
  obtain rfl := k (Subtype.ext (pair_inj.mp t).1 : l j = l i)
  exact Subtype.ext (pair_inj.mp t).2.symm

theorem sequence_code (h : Strong a.val) (d : Space o) :
    ∃ b : Set.Iio o, ∀ x : ℕ → Space o, (∀ i, objMem (x i) d) →
      ∃ c, objMem c (levels o b) ∧ ∀ i, read c (h.slot i) = x i :=
  label_code h d h.slot h.slot_inj h.slot_lt

end Carrier

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.label_code
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Carrier.sequence_code
