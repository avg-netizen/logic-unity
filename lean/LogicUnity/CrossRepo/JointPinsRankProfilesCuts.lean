import LogicUnity.CrossRepo.JointPinsRankExactCut
import LogicUnity.CrossRepo.JointPinsRankReindexArrow

/-!
# The restrictions read from a single row of a profile

Fix one critical sequence once and for all. Equality at a single cut
controls every smaller cut and the whole bounded action.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace Profiles
open Horizon LaverFBridge
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "Ar" => Self ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
variable {u v : Self ho} {n m : ℕ}

abbrev Row (b : Set.Iio o) := Set (Set.Iio b) → O → Prop
abbrev Data := ∀ n, Row (κ n)

def trace (u : Ar) : Data z := fun n => UnaryProbe u (κ n)

theorem exact_row (u v : Ar) (n : ℕ) :
    trace z u n = trace z v n ↔ ∀ x : Space o, x.val.rank ≤ (κ n).val → u.val.val x = v.val.val x := by
  have e := unary_exact (uWord A z n) u v
  rw [crit_uWord] at e
  exact ⟨fun k => e.mp (fun s p => iff_of_eq (congrFun (congrFun k s) p)),
    fun t => funext fun S => funext fun p => propext (e.mpr t S p)⟩

theorem lower (l : m ≤ n) (e : trace z u n = trace z v n) :
    trace z u m = trace z v m :=
  (exact_row z _ _ _).mpr fun x p =>
    (exact_row z _ _ _).mp e x (p.trans ((kappa_strictMono A z).monotone l))

theorem trace_inj : Function.Injective (trace z) := by
  intro u v e
  exact (unary_recovery z u v).mpr fun _ _ _ =>
    iff_of_eq (congrFun (congrFun (congrFun e _) _) _)

def Moving (R : Data z) := ∃ n, R n Set.univ (κ n)

theorem trace_moves (u : Ar) : Moving z (trace z u) := by
  obtain ⟨n,t⟩ := orbit_cofinal z ((A).crit u)
  refine ⟨n,(single_univ u _ _).mpr ?_⟩
  obtain ⟨i,l⟩ := orbit_cofinal u (κ n)
  by_contra! r
  have p (j) : kappa A u j ≤ κ n := by
    induction j with
    | zero => exact t.le
    | succ j ih => exact ((A).act_strictMono u).monotone ih |>.trans r
  exact l.not_ge (p i)


end Profiles

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.exact_row
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.trace_inj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.trace_moves
