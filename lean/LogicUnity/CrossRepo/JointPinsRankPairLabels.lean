import LogicUnity.CrossRepo.JointPinsRankPairOrder

/-!
# A canonical bijection of pairs with the labels below a critical point

Every proper initial segment of the pair order fits in a lower rank.
Conversely the diagonal is an increasing copy of the original labels.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon LaverFBridge
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "Ar" => Self ho
variable {d b : Set.Iio o} {u v : Self ho} {c x : Space o}

namespace PairOrder

theorem at_critical (u : Ar) :
    Nonempty ((@Precedes (Set.Iio ((A).crit u)) _) ≃r (fun i j : Set.Iio ((A).crit u) => i < j)) := by
  let b := firstMove u.val
  let I := Set.Iio b
  have h : IsSuccPrelimit b.val := Strong.prelimit (a:=u.val) u.prop
  apply Ordinal.type_eq.mp
  apply le_antisymm
  · by_contra! w
    obtain ⟨g⟩ := Ordinal.type_lt_iff.mp w
    let m : I := max g.top.1 g.top.2
    let a : O := ⟨succ m.val.val,ho.succ_lt m.val.prop⟩
    have t : a < b := h.succ_lt m.prop
    obtain ⟨i,l,p⟩ := room t h
    have x (j : I) : max (g j).1 (g j).2 ≤ m :=
      ((precedes _ _).mp (g.lt_top j)).elim le_of_lt (fun r => r.1.le)
    have y {k : I} (r : k ≤ m) : objMem (levels o k.val) (levels o a) :=
      level_lt.mpr (show k.val.val < succ m.val.val from lt_succ_of_le r)
    let f : I → Cut i := fun j => ⟨_,pair_mem ho (y ((le_max_left _ _).trans (x j)))
      (y ((le_max_right _ _).trans (x j))) l⟩
    have e : Function.Injective f := by
      intro j k r
      obtain ⟨r,s⟩ := pair_inj_code ho (congrArg Subtype.val r)
      exact g.injective (Prod.ext (Subtype.ext ((levels o).injective r))
        (Subtype.ext ((levels o).injective s)))
    letI : Nonempty (Set.Iio b) := ⟨m⟩
    exact Strong.no_surjection (a:=u.val) u.prop p _ (Function.invFun_surjective e)
  apply Ordinal.type_le_iff'.mpr
  refine ⟨⟨⟨fun j => (j,j),fun _ _ r => congrArg Prod.fst r⟩,?_⟩⟩
  intro i j
  change Precedes (i,i) (j,j) ↔ i < j
  rw [precedes]
  simp only [max_self]
  grind

end PairOrder

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.PairOrder.at_critical
