import LogicUnity.CrossRepo.JointPinsRankReindexPartial

/-!
# Reading the left tail from a partial application graph

The first nonfixed label b and the part of the graph above b
determine the increasing enumeration of the left image there.
For a square the image of b recovers where that enumeration began.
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

theorem enumerate {c : ℕ} (h : StrictMono f) (d : StrictMono g)
    (t : f a = g c) (r : ∀ i ≥ f a, i ∈ Set.range f ↔ i ∈ Set.range g) :
    ∀ j, f (a+j) = g (c+j) := by
  intro j
  induction j with
  | zero => exact t
  | succ j ih =>
    have x := h (Nat.lt_succ_self (a+j))
    have y := d (Nat.lt_succ_self (c+j))
    obtain ⟨i,e⟩ := (r _ (h.monotone (show a ≤ a+j+1 by omega))).mp ⟨_,rfl⟩
    obtain ⟨k,u⟩ := (r _ (t.trans_le (d.monotone (show c ≤ c+j+1 by omega)))).mpr ⟨_,rfl⟩
    have p := d.lt_iff_lt.mp (ih.symm.trans_lt (x.trans_eq e.symm))
    have q := h.lt_iff_lt.mp (ih.trans_lt (y.trans_eq u.symm))
    exact le_antisymm ((h.monotone (Nat.succ_le_of_lt q)).trans_eq u)
      ((d.monotone (Nat.succ_le_of_lt p)).trans_eq e)

theorem same_root {c : ℕ} (h : StrictMono f) (d : StrictMono g)
    (p : ∀ i < a, f i = i) (q : ∀ i < c, g i = i)
    (t : f a = g c) (r : ∀ i ≥ f a, i ∈ Set.range f ↔ i ∈ Set.range g)
    (e : f (f a) = g (g c)) : f = g := by
  have k : a ≤ f a := h.le_apply
  have l : c ≤ g c := d.le_apply
  have s := enumerate h d t r
  have b := s (f a - a)
  rw [Nat.add_sub_of_le k,e] at b
  have v := d.injective b
  have w : c = a := by omega
  subst c
  funext i
  rcases lt_or_ge i a with y|y
  · exact (p _ y).trans (q _ y).symm
  simpa only [Nat.add_sub_of_le y] using s (i-a)

def SameGraph (x y : Ar) :=
  ∀ i j, (A).act x (κ i) = κ j ↔ (A).act y (κ i) = κ j

theorem SameGraph.same_start {x y : Ar} {c : ℕ} (t : SameGraph z x y)
    (u : (A).crit x = κ a) (v : (A).crit y = κ c) : a = c := by
  have r : (A).act x (κ a) ≠ κ a := by rw [←u]; exact ((A).crit_lt x).ne'
  have s : (A).act y (κ c) ≠ κ c := by rw [←v]; exact ((A).crit_lt y).ne'
  rcases lt_trichotomy a c with h|h|h
  · exact (r ((t a a).mpr ((A).crit_fix y _ ((kappa_strictMono A z h).trans_eq v.symm)))).elim
  · exact h
  exact (s ((t c c).mp ((A).crit_fix x _ ((kappa_strictMono A z h).trans_eq u.symm)))).elim

theorem square_domain (h : StrictMono f) (u : f ≠ id)
    (p : ∀ i < a, f i = i) (m : a < f a) (t : f a ≤ i) :
    (∃ j, (A).act ((A).app (arrow z h u) (arrow z h u)) (κ i) = κ j) ↔
      i ∈ Set.range f := by
  constructor
  · rintro ⟨j,e⟩
    obtain ⟨k,w,_⟩ := ((graph z h u h u p m i j).mp e).resolve_left (fun l => t.not_gt l.1)
    exact ⟨k,w⟩
  rintro ⟨k,rfl⟩
  exact ⟨_,hit z h u h u k⟩


end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.enumerate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.same_root
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.SameGraph.same_start
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.square_domain
