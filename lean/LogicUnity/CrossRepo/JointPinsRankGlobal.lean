import LogicUnity.CrossRepo.JointPinsRankExists

/-!
# Transfer for first-order formulas with unbounded quantifiers

The language has equality, order and the native image facts on all
finite lists and at all strides.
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

local notation "j" => Horizon.index a
local notation "U'" => Set.Iio b
local notation "V'" => Set.Iio (Horizon.index a b)
variable [Nonempty (Set.Iio b)] [Nonempty (Set.Iio (Horizon.index a b))]

open FactLogic (Fm Sat bd sat_congr)
local notation "O" => Set.Iio o

local notation "prepend" => FactLogic.push

theorem Strong.truth (h : Strong a.val) (w : Exhaustible o) (φ : Fm) : Truth h φ := by
  induction φ with
  | lt i k =>
    intro d _ _ v
    exact (h.pres d).lt_iff_ae (v i) (v k)
  | eq i k =>
    intro d _ _ v
    have u := (h.pres d).eq_iff_ae (v i) (v k)
    refine ⟨fun t => (h.pres d).ae_mono (u.mp (Subtype.ext t)) ?_,fun t => ?_⟩
    · exact fun _ q => congrArg Subtype.val q
    exact congrArg Subtype.val (u.mpr ((h.pres d).ae_mono t fun _ q => Subtype.ext q))
  | fact I l =>
    intro d _ _ v
    have t := h.los (I.map v) l
    simp only [List.map_map] at t
    exact t
  | neg φ ih =>
    intro d _ _ v
    have e := ih d v
    constructor
    · intro t
      exact ((h.pres d).supp_dich (h.sat_supported φ v)).resolve_left (fun u => t (e.mpr u))
    intro t u
    exact GenLos.Pres.AE.not_compl (E:=h.pres d) (e.mp u) t
  | and φ ψ ih ik =>
    intro d _ _ v
    exact ⟨fun t => ((ih d v).mp t.1).inter ((ik d v).mp t.2),
      fun t => ⟨(ih d v).mpr (t.mono fun _ z => z.1),(ik d v).mpr (t.mono fun _ z => z.2)⟩⟩
  | ex φ ih => exact ih.ex w

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.truth
