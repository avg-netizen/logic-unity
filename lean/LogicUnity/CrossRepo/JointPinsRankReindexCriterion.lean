import LogicUnity.CrossRepo.JointPinsRankReindexClosed

/-!
# Exactly when application stays in the lifted family

Let a be the first index moved by the right operand. It is necessary
and sufficient that the left operand omit nothing after its value at
a. In the positive case the resulting index map is forced everywhere.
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

def Tail (f : ℕ → ℕ) (a : ℕ) := ∀ k ≥ a, f (k+1) = f k + 1

theorem Tail.translate (t : Tail f a) (h : StrictMono f) (u : f ≠ id) :
    ∃ k : ℕ, ∀ i ≥ a, f i = i + (k+1) := by
  have e (i) (p : a ≤ i) : f i = i + (f a - a) := by
    have : a ≤ f a := h.le_apply
    induction i,p using Nat.le_induction with
    | base => omega
    | succ i p ih => rw [t i p,ih]; omega
  rcases w : f a - a with _|k
  · exact (u (RealizeRestriction.eventual_id h (fun i p => (e i p).trans (by rw [w])))).elim
  exact ⟨k,fun i p => (e i p).trans (by rw [w])⟩

theorem tail_of_preserved (h : StrictMono f) (u : f ≠ id) (d : StrictMono g) (v : g ≠ id)
    (m : a < g a) (t : Preserves z ((A).app (arrow z h u) (arrow z d v))) : Tail f a := by
  intro k r
  have l : f k + 1 ≤ f (k+1) := h (Nat.lt_succ_self k)
  by_contra e
  have w := l.lt_of_ne (Ne.symm e)
  obtain ⟨j,q⟩ := t (f k+1)
  obtain ⟨b,c⟩ := gap z h u d v (RealizeRestriction.rise d m r) w _ (Nat.lt_succ_self _) w
  have a' := (kappa_strictMono A z).lt_iff_lt.mp (b.trans_eq q)
  have b' := (kappa_strictMono A z).lt_iff_lt.mp (q.symm.trans_lt c)
  omega

theorem criterion (h : StrictMono f) (u : f ≠ id) (d : StrictMono g) (v : g ≠ id)
    (p : ∀ i < a, g i = i) (m : a < g a) :
    let w := (A).app (arrow z h u) (arrow z d v)
    (Lifted z w ↔ Tail f a) ∧ (Preserves z w ↔ Tail f a) := by
  intro w
  have r : Tail f a → Lifted z w := by
    intro t
    obtain ⟨k,q⟩ := t.translate h u
    exact applied z h u d v p m q
  have s : Lifted z w → Preserves z w := fun t => preserves z ((closure z w).mp t)
  have y : Preserves z w → Tail f a := tail_of_preserved z h u d v m
  exact ⟨⟨y ∘ s,r⟩,⟨y,s ∘ r⟩⟩

theorem application_formula (h : StrictMono f) (u : f ≠ id) (d : StrictMono g) (v : g ≠ id)
    (p : ∀ i < a, g i = i) (m : a < g a) (t : Tail f a) :
    let w := (A).app (arrow z h u) (arrow z d v)
    ∃ (r : ℕ → ℕ) (s : StrictMono r) (k : r ≠ id),
      w = arrow z s k ∧ ∀ i, r i = if i < f a then i else f (g (i - (f a - a))) := by
  intro w
  obtain ⟨r,s,k,e⟩ := (criterion z h u d v p m).1.mpr t
  have c : (A).crit w = κ (f a) := by
    unfold w
    rw [(A).crit_app,arrow_crit z d v p m,arrow_act]
  obtain ⟨j,l⟩ := t.translate h u
  refine ⟨r,s,k,e,fun i => (kappa_strictMono A z).injective ?_⟩
  rw [←arrow_act z s k i,←e]
  split
  · rename_i b
    exact (A).crit_fix w _ ((kappa_strictMono A z b).trans_eq c.symm)
  rename_i b
  have x := l a le_rfl
  let q := i - (f a - a)
  have y : f q = i := by
    rw [l q (by unfold q;omega)]
    unfold q
    omega
  exact (congrArg (fun j => (A).act w (κ j)) y.symm).trans (hit z h u d v q)


end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.Tail.translate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.tail_of_preserved
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.criterion
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.application_formula
