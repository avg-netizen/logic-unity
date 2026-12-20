import LogicUnity.CrossRepo.JointPinsRankReindexWords

/-!
# Moving the first omitted point to the left

If a word first moves index a, its actual action factors as omission
a after a shorter word. Only the elementary braid is used.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace Reindex
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
variable {ho : IsSuccPrelimit o} {l r : List ℕ} {a b i k n : ℕ} {f g : ℕ → ℕ}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o

theorem route_eq (e : onRank z l = onRank z r) : route l = route r := by
  funext j
  apply (kappa_strictMono A z).injective
  apply (levels o).injective
  rw [←onRank_point z,←onRank_point z,e]

theorem head_le (p : ℕ) (l : List ℕ) (j : ℕ) : route l j ≤ route (p::l) j := by
  exact (skipAt_mono p).le_apply

theorem head_moves (p : ℕ) (l : List ℕ) : p < route (p::l) p := by
  have h : p ≤ route l p := (strict l).le_apply
  exact lt_of_lt_of_le (show p < skipAt p p by simp [skipAt]) ((skipAt_mono p).monotone h)

theorem tail_fix {p : ℕ} (e : ∀ j < n, route (p::l) j = j) :
    ∀ j < n, route l j = j :=
  fun j h => le_antisymm ((head_le p l j).trans_eq (e j h)) (strict l).le_apply

theorem low (e : ∀ j < n, route l j = j) : ∀ p ∈ l, n ≤ p := by
  induction l with
  | nil => simp
  | cons p l ih =>
    intro q h
    rcases List.mem_cons.mp h with rfl|m
    · exact not_lt.mp (fun h => (head_moves q l).ne (e q h).symm)
    exact ih (tail_fix e) q m

theorem peel (e : ∀ j < a, route l j = j) (t : a < route l a) :
    ∃ r, r.length + 1 = l.length ∧ onRank z l = onRank z (a::r) := by
  induction l with
  | nil => exact (lt_irrefl a t).elim
  | cons p l ih =>
    have k := low e p List.mem_cons_self
    rcases k.eq_or_lt with rfl|w
    · exact ⟨l,rfl,rfl⟩
    have m : a < route l a := by
      by_contra! s
      have v := le_antisymm s (strict l).le_apply
      rw [route,Function.comp_apply,v,skipAt,if_pos w] at t
      exact t.false
    obtain ⟨r,d,u⟩ := ih (tail_fix e) m
    refine ⟨(p-1)::r,by simp [d],?_⟩
    have v := commute z (show a ≤ p-1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at v
    rw [onRank,u]
    exact congrArg (fun f : Space o → Space o => f ∘ onRank z r) v.symm

end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.route_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.head_moves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.tail_fix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.peel
