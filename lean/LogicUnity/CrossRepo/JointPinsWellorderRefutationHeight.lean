import LogicUnity.CrossRepo.JointPinsWellorderRankCut

/-!
# Every short refutation reflects under a pure rank embedding

If the failed bound has any derivation of height at most the order
type of the rank, the shifted bound fails too. The criterion uses
only the original actions and explicitly allows arbitrary labels.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
local notation "act" => Bounds.actions A z
variable {R : Bounds.Problem} {x : ℕ → Set.Iio o} {i : ℕ}
local notation "Ref" => Bounds.Problem.Refutation
local notation "Win" => Bounds.Problem.Wins

theorem Failure.rank {a : O} (t : Failure z R i a) :
    typeLT O < R.rank act i a := by
  obtain ⟨y,m,l⟩ := t.1
  have u : a < Bounds.Problem.least (feasible z m) i :=
    lt_of_not_ge fun b => t.2 ((Bounds.Problem.atMost_iff (feasible z m) i a).mpr b)
  obtain ⟨v,w,h⟩ := trace_at z m ((loses_iff z (feasible z m)).mpr
    (l.trans_lt ((Horizon.index_strict z.val) u)))
  have k := h.down.rank_large z 0 a (show (y ∘ v) 0 ≤ (j) a from by simpa [w] using l)
    (R.monotone_rank act (v 0))
  simpa only [Function.comp_apply,w] using k

theorem Failure.tall {a : O} (t : Failure z R i a) (d : Ref R act i a) :
    typeLT O < d.height :=
  (t.rank z).trans_le
    (Bounds.Problem.rank_le (fun k => ((A).act_strictMono (D k)).monotone) d)

theorem short {a : O} (d : Ref R act i a) (b : d.height ≤ typeLT O) :
    ¬R.AtMost (Bounds.tail act) i ((j) a) := by
  intro t
  have h : Failure z R i a :=
    ⟨t,fun ⟨_,m,l⟩ => d.excludes (fun k => ((A).act_strictMono (D k)).monotone) m l⟩
  exact (h.tall z d).not_ge b

def Short :=
  ∀ R : Bounds.Problem, R.Feasible act → ∀ i a, ¬R.AtMost act i a →
    ∃ d : Ref R act i a, d.height ≤ typeLT O

theorem Short.solvable (u : Short z) : Solvable act := by
  apply Reflects.solvable
  intro R r a w
  by_contra h
  obtain ⟨d,t⟩ := u R (feasible z w.choose_spec.1) r a h
  exact short z d t w

theorem Short.critical (u : Short z) : Critical := (u.solvable z).critical

theorem Short.tables (u : Short z) : Tables := (u.solvable z).tables


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Failure.rank
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Failure.tall
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.short
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Short.solvable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Short.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Short.tables
