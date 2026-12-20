import LogicUnity.CrossRepo.JointPinsWellorderFrontier

/-!
# Refutation heights only on strict edges of one chosen column

Each problem may choose a column and a lower cutoff. It suffices
to bound the minimal proof heights for the remaining strict edges.
A failure of the tests forces a single problem meeting the first
excluded ordinal in every column, arbitrarily high in the rank.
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
open Terms
variable {r : ℕ → Set.Iio o → Ordinal.{u+1}} {δ α : Ordinal.{u+1}} {N : ℕ}

local notation "F" => fun n => Bounds.actions A (D n)

def LowEdges (T : ℕ → Ordinal.{u+1} → Prop) :=
  ∀ (R : Bounds.Problem) (t : R.Feasible act), ∃ n d, ∀ a b, R.lt a b →
    d < column z t (n+1) a → T n (R.rank ((F) n) b (column z t n a))

theorem LowEdges.interleave {T : ℕ → Ordinal.{u+1} → Prop}
    (h : LowEdges z T) (v : ∀ n β, T n β → Safe (D n) β) : Interleave z := by
  intro R t
  obtain ⟨n,d,u⟩ := h R t
  refine ⟨n,d,?_⟩
  intro a b r l
  have w := v n _ (u a b r l)
  by_contra! k
  rw [column_next] at k
  have p := (stage_iff z R n).mpr t
  have m : Failure (D n) R b (column z t n a) := by
    refine ⟨⟨_,Bounds.Problem.solves_least ((higher_iff z R n).mpr t),k⟩,?_⟩
    intro e
    exact ((Bounds.Problem.solves_least p).1 _ _ r).not_ge
      ((Bounds.Problem.atMost_iff p _ _).mp e)
  exact (m.safe_lt _ w).false

theorem LowEdges.critical (h : LowEdges z (fun n => Safe (D n))) : Critical :=
  (h.interleave z (fun _ _ e => e)).critical z

theorem low_gamma (h : LowEdges z (fun _ β => β ≤ Ordinal.nfp gamma (succ (typeLT O)))) :
    Critical ∧ Tables := by
  have m := h.interleave z (fun n _ e => ((Safe.base (D n)).gamma_next _).mono _ e)
  exact ⟨m.critical z,m.tables z⟩

theorem one_problem_high (h : ¬Critical) :
    ∃ R : Bounds.Problem, ∃ t : R.Feasible act, ∀ n, ∃ δ, Frontier (D n) δ ∧
      ∀ d, ∃ a b, Blocking (D n) R (column z t n) (column z t (n+1)) d a b ∧
        δ ≤ R.rank ((F) n) b (column z t n a) := by
  obtain ⟨R,t,u⟩ := one_problem z h
  refine ⟨R,t,?_⟩
  intro n
  obtain ⟨_,_,w⟩ := u n (κ 0)
  obtain ⟨δ,_,r⟩ := w.failure.frontier (D n)
  refine ⟨δ,r,?_⟩
  intro d
  obtain ⟨a,b,e⟩ := u n d
  exact ⟨a,b,e,r.bound _ e.failure⟩

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.LowEdges.interleave
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.LowEdges.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.low_gamma
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.one_problem_high
