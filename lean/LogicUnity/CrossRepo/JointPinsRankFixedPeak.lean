import LogicUnity.CrossRepo.JointPinsRankOrbit
import LogicUnity.CrossRepo.JointPinsRankBoundedLos

/-!
# A bounded critical sequence would have a fixed supremum

Countable fusion rules out any point below the image of the supremum
which lies above every image of a sequence term.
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
local notation "j" => Horizon.index a
local notation "κ" => firstMove a
local notation "O" => Set.Iio o
variable {b : Set.Iio o}

theorem Peak.fixed (p : Peak a b) (h : Strong a.val) : j b = b := by
  refine le_antisymm (le_of_not_gt ?_) (Horizon.index_strict a).le_apply
  intro u
  let y : Set.Iio (j b) := ⟨b,u⟩
  let x := fun n => (⟨criticalSeq a n,p.above n⟩ : Set.Iio b)
  letI : Nonempty (Set.Iio b) := ⟨x 0⟩
  letI : Nonempty (Set.Iio (j b)) := ⟨y⟩
  let G := h.pres b
  have m (n) : G.AE {s | x n < s y} := by
    have e : G.AE {s | s (under a b (x n)) = x n} := h.constants _
    have t : under a b (x n) < y := p.above (n+1)
    exact (e.inter ((G.lt_iff_ae _ _).mp t)).mono fun _ v =>
      (show _ = x n from v.1).symm.trans_lt v.2
  obtain ⟨s,r⟩ := G.fusion _ m
  obtain ⟨n,l⟩ := p.near _ (s y).prop
  exact l.not_ge (show criticalSeq a n < (s y).val from r n).le

theorem Peak.maps (p : Peak a b) {x : O} (l : x < b) : j x < b := by
  obtain ⟨n,m⟩ := p.near x l
  exact (Horizon.index_strict a m).trans (p.above (n+1))

noncomputable def Peak.motion (p : Peak a b) : Set.Iio b ↪ Set.Iio b where
  toFun x := ⟨j x.val,p.maps x.prop⟩
  inj' := fun _ _ e => Subtype.ext ((Horizon.index_strict a).injective (congrArg Subtype.val e))

theorem misses_first (a : (horizon ho).Arrow) (i : Set.Iio o) :
    Horizon.index a i ≠ firstMove a := by
  rcases lt_or_ge i (firstMove a) with l|l
  · exact ((earlier a l).trans_lt l).ne
  exact ((first_lt a).trans_le ((Horizon.index_strict a).monotone l)).ne'

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Peak.fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Peak.maps
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.misses_first
