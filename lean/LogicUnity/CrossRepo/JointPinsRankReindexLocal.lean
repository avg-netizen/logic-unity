import LogicUnity.CrossRepo.JointPinsRankReindexPeel

/-!
# Agreement of finite omissions on an entire initial rank

For a word and a rank V at κₙ, the first n entries of the induced
index map determine the whole restriction. Every finite prefix of
a strictly increasing map has such a word.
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

theorem local_word {l r : List ℕ} (h : ∀ j < n, route l j = route r j)
    {x : Space o} (m : objMem x (V (κ n))) : onRank z l x = onRank z r x := by
  classical
  by_cases t : ∃ i, i < n ∧ i < route l i
  · let j := Nat.find t
    obtain ⟨s,w⟩ := Nat.find_spec t
    have e : ∀ i < j, route l i = i := by
      intro i p
      exact le_antisymm (not_lt.mp (fun q => Nat.find_min t p ⟨p.trans s,q⟩)) (strict l).le_apply
    have d : ∀ i < j, route r i = i := fun i p => (h i (p.trans s)).symm.trans (e i p)
    obtain ⟨u,p,f⟩ := peel z e w
    obtain ⟨v,q,g⟩ := peel z d (w.trans_eq (h _ s))
    have a : ∀ i < n, route u i = route v i := by
      intro i y
      apply (skipAt_mono j).injective
      exact (congrFun (route_eq z f) i).symm.trans ((h _ y).trans (congrFun (route_eq z g) i))
    rw [f,g,onRank,onRank,Function.comp_apply,Function.comp_apply,local_word a m]
  have e : ∀ i < n, route l i = i := fun i p =>
    le_antisymm (not_lt.mp (fun q => t ⟨i,p,q⟩)) (strict l).le_apply
  have d : ∀ i < n, route r i = i := fun i p => (h i p).symm.trans (e i p)
  exact (below z (low e) m).trans (below z (low d) m).symm
termination_by l.length
decreasing_by omega

theorem translated (h : StrictMono f) (t : ∀ i ≥ n, f i = i + k) :
    ∃ l, route l = f := by
  induction k generalizing f with
  | zero => exact ⟨[],(RealizeRestriction.eventual_id h t).symm⟩
  | succ k ih =>
    obtain ⟨p,g,l,u,rfl⟩ := RealizeRestriction.peel h t
    obtain ⟨r,rfl⟩ := ih l u
    exact ⟨p::r,rfl⟩

theorem approximate (h : StrictMono f) (n : ℕ) : ∃ l, ∀ i ≤ n, route l i = f i := by
  let g := fun i => if i < n then f i else i + (f n - n)
  have b : n ≤ f n := h.le_apply
  have t : StrictMono g := by
    intro i j r
    have := h r
    by_cases l : i < n
    · have := h l
      simp only [g,if_pos l]
      split <;> omega
    simp only [g,if_neg l,if_neg (show ¬j<n by omega)]
    omega
  obtain ⟨l,e⟩ := translated t (n:=n) (k:=f n - n) (fun i p => if_neg p.not_gt)
  refine ⟨l,fun i p => ?_⟩
  rw [e]
  unfold g
  split
  · rfl
  have : i = n := by omega
  subst i
  omega


end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.local_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.translated
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.approximate
