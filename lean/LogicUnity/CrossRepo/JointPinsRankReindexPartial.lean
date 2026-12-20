import LogicUnity.CrossRepo.JointPinsRankReindexCriterion

/-!
# Literal graph on the critical sequence, including negative answers

Before the new critical point the map fixes the label. At an index
in the range of the left action the braid gives the image. Every
other index above the cut lands strictly between successive labels.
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

theorem missing (h : StrictMono f) (s : f a ≤ n) (r : n ∉ Set.range f) :
    ∃ k ≥ a, f k < n ∧ n < f (k+1) := by
  classical
  have e : ∃ i, n < f i := ⟨n+1,(Nat.lt_succ_self n).trans_le h.le_apply⟩
  have p := Nat.find_spec e
  have t : a < Nat.find e := h.lt_iff_lt.mp (s.trans_lt p)
  refine ⟨Nat.find e - 1,by omega,?_,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find e)]⟩
  exact (not_lt.mp (Nat.find_min e (by omega : Nat.find e - 1 < Nat.find e))).lt_of_ne
    (fun w => r ⟨_,w⟩)

theorem off (h : StrictMono f) (u : f ≠ id) (d : StrictMono g) (v : g ≠ id)
    (m : a < g a) (s : f a ≤ n) (r : n ∉ Set.range f) :
    let y := (A).act ((A).app (arrow z h u) (arrow z d v)) (κ n)
    ∃ k ≥ a, f k < n ∧ n < f (k+1) ∧ κ (f (g k)) < y ∧ y < κ (f (g k)+1) := by
  obtain ⟨j,q,l,t⟩ := missing h s r
  exact ⟨j,q,l,t,gap z h u d v (RealizeRestriction.rise d m q)
    (by omega : f j+1 < f (j+1)) n l t⟩

theorem graph (h : StrictMono f) (u : f ≠ id) (d : StrictMono g) (v : g ≠ id)
    (p : ∀ i < a, g i = i) (m : a < g a) (i j : ℕ) :
    (A).act ((A).app (arrow z h u) (arrow z d v)) (κ i) = κ j ↔
      (i < f a ∧ j = i) ∨ ∃ k, f k = i ∧ f (g k) = j := by
  let w := (A).app (arrow z h u) (arrow z d v)
  have t (l : i < f a) : (A).act w (κ i) = κ i := by
    apply (A).crit_fix
    unfold w
    rw [(A).crit_app,arrow_crit z d v p m,arrow_act]
    exact kappa_strictMono A z l
  constructor
  · intro e
    rcases lt_or_ge i (f a) with l|l
    · exact .inl ⟨l,(kappa_strictMono A z).injective (e.symm.trans (t l))⟩
    by_cases r : i ∈ Set.range f
    · obtain ⟨k,rfl⟩ := r
      exact .inr ⟨k,rfl,(kappa_strictMono A z).injective ((hit z h u d v k).symm.trans e)⟩
    obtain ⟨k,_,_,_,b,c⟩ := off z h u d v m l r
    have y := (kappa_strictMono A z).lt_iff_lt.mp (b.trans_eq e)
    have q := (kappa_strictMono A z).lt_iff_lt.mp (e.symm.trans_lt c)
    omega
  rintro (⟨l,rfl⟩|⟨k,rfl,rfl⟩)
  · exact t l
  exact hit z h u d v k


end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.missing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.off
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.graph
