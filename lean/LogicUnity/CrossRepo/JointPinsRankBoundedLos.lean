import LogicUnity.CrossRepo.JointPinsRankPosition

/-!
# Transfer of the native image facts below an arbitrary cut

Apply the general Łoś theorem to the orders extended by omega, then
remove the tail using the initial segment theorem. This yields an
equivalence for facts of the ambient rank on either side.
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

namespace WithTail
attribute [local instance] wf

universe v w
variable {X : Type v} {D : Type w} [SemilatticeSup D] [OrderBot D]

include ho in
theorem ambient (E : Pres (Set.Iio d) X D (Set.Iio b))
    (xs : List (Set.Iio b)) (l : ℕ) :
    Ft (xs.map Subtype.val) l ↔
      E.AE {s | Ft (xs.map (fun p => (E.val p s).val)) l} := by
  have k : Ft ((xs.map lo).map (place ho b)) l ↔
      (extend E).AE {s | Ft ((xs.map lo).map ((extend E).val · s)) l} :=
    (fact_iff ho b _ _).symm.trans (GenLos.los' (extend E) _ _)
  rw [List.map_map] at k
  have r (s) : Ft ((xs.map lo).map ((extend E).val · s)) l ↔
      Ft (xs.map (fun p => (E.val p s).val)) l := by
    rw [fact_iff ho d,List.map_map,List.map_map]
    rfl
  exact k.trans ⟨fun t => E.ae_mono t fun s => (r s).mp,
    fun t => E.ae_mono t fun s => (r s).mpr⟩

end WithTail

theorem Strong.ordered (h : Strong a.val) (d : Set.Iio o) :
    (h.initial d).OrderedByMem :=
  ⟨fun _ _ => level_lt,fun _ _ => level_lt⟩

noncomputable def Strong.pres (h : Strong a.val) (d : Set.Iio o)
    [Nonempty (Set.Iio d)] [Nonempty (Set.Iio (Horizon.index a d))] :
    Pres (Set.Iio d) (Set.Iio (Horizon.index a d) → Set.Iio d)
      (Finset (Set.Iio (Horizon.index a d))) (Set.Iio (Horizon.index a d)) :=
  Carrier.presentation (h.ordered d) h

theorem Strong.los (h : Strong a.val) [Nonempty (Set.Iio d)]
    [Nonempty (Set.Iio (Horizon.index a d))]
    (xs : List (Set.Iio (Horizon.index a d))) (l : ℕ) :
    Ft (xs.map Subtype.val) l ↔
      (h.initial d).Large {s | Ft (xs.map (fun p => (s p).val)) l} :=
  WithTail.ambient (ho:=ho) (h.pres d) xs l

noncomputable def under (a : (horizon ho).Arrow) (d : Set.Iio o) (x : Set.Iio d) :
    Set.Iio (Horizon.index a d) :=
  ⟨Horizon.index a x.val,Horizon.index_strict a x.prop⟩

theorem Strong.constants (h : Strong a.val) [Nonempty (Set.Iio d)]
    [Nonempty (Set.Iio (Horizon.index a d))] (x : Set.Iio d) :
    (h.initial d).Large {s | s (under a d x) = x} :=
  ((h.initial d).const_large h _ _).mp (point_index a x.val)


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.WithTail.ambient
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.ordered
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.pres
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.los
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.constants
