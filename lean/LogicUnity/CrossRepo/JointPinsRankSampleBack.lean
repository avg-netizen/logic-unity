import LogicUnity.CrossRepo.JointPinsRankBoundedLos

/-!
# One sample for all countable requests, keeping order and constants

Each target in the original range comes back to its unique preimage.
The additional tests can have different supports.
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

theorem Strong.pin_large (h : Strong a.val) (y : V) :
    (h.initial d).Large {s | ∀ i, under a d i = y → s y = i} := by
  by_cases u : ∃ i, under a d i = y
  · obtain ⟨i,rfl⟩ := u
    refine (h.constants i).mono fun s t j e => ?_
    have r : j = i := Subtype.ext ((Horizon.index_strict a).injective (congrArg Subtype.val e))
    exact (show s (under a d i) = i from t).trans r.symm
  exact (h.initial d).large_univ.mono fun _ _ i e => (u ⟨i,e⟩).elim

theorem Strong.common_sample (h : Strong a.val) (F : Set (V)) (k : F.Countable)
    {ι : Type*} [Countable ι] (T : ι → Set (V → U)) (m : ∀ i, (h.initial d).Large (T i)) :
    ∃ s : V → U, (∀ x ∈ F, ∀ y ∈ F, x < y ↔ s x < s y) ∧
      (∀ i, under a d i ∈ F → s (under a d i) = i) ∧ ∀ i, s ∈ T i := by
  letI : Countable F := k.to_subtype
  let R : (F × F) ⊕ F ⊕ ι ⊕ Unit → Set (V → U) :=
    Sum.elim (fun p => {s | p.1.val < p.2.val ↔ s p.1.val < s p.2.val})
      (Sum.elim (fun p => {s | ∀ i, under a d i = p.val → s p.val = i})
        (Sum.elim T (fun _ => Set.univ)))
  have r (i) : (h.pres d).AE (R i) := by
    rcases i with p|p|i|u
    · exact (h.pres d).pair_ae p.1.val p.2.val
    · exact h.pin_large p.val
    · exact m i
    exact (h.pres d).ae_univ
  obtain ⟨s,w⟩ := (h.pres d).fusion' R r
  exact ⟨s,fun _ x _ y => w (.inl (⟨_,x⟩,⟨_,y⟩)),
    fun i t => w (.inr (.inl ⟨_,t⟩)) i rfl,fun i => w (.inr (.inr (.inl i)))⟩

theorem Strong.signed_large (h : Strong a.val) (xs : List (V)) (l : ℕ) :
    (h.initial d).Large {s | Ft (xs.map Subtype.val) l ↔
      Ft (xs.map (fun p => (s p).val)) l} := by
  let T := {s : V → U | Ft (xs.map (fun p => (s p).val)) l}
  have r : (h.pres d).Supp ((h.pres d).ar xs) T := by
    intro s t m v
    have u : xs.map s = xs.map t := (h.pres d).map_supp le_rfl m
    change Ft (xs.map (Subtype.val ∘ t)) l
    rw [←List.map_map,←u,List.map_map]
    exact v
  rcases (h.pres d).supp_dich r with k|k
  · have w := (h.los xs l).mpr k
    exact Carrier.Large.mono (D:=h.initial d) (S:=T) k fun s t => iff_of_true w t
  have w : ¬Ft (xs.map Subtype.val) l := fun f =>
    (GenLos.Pres.AE.not_compl (E:=h.pres d) (T:=T) ((h.los xs l).mp f) k)
  exact Carrier.Large.mono (D:=h.initial d) (S:=Tᶜ) k fun s t => iff_of_false w t


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.pin_large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.common_sample
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.signed_large
