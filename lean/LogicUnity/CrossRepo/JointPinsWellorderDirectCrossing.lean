import LogicUnity.CrossRepo.JointPinsWellorderDirectBlockLeg
import LogicUnity.CrossRepo.JointPinsWellorderDirectUnion

/-!
# No bound above a supported critical point is closed under the mover
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "Shift" => ordinals z X
variable {i j n : ℕ} {d : Set.Iio o}
open RealizeAbstractRestriction
local notation "Y₀" => X ⊕ₗ ℕ

theorem crosses (u : Move z X) (i : Height z X) (l : critical z u < i) :
    ∃ j, j < i ∧ i ≤ onLevels z u j := by
  obtain ⟨F,a,d,rfl,rfl⟩ := (movers z X).together (Shift) u i
  rw [critical_put,put_lt] at l
  by_contra! t
  have w (j : O) (h : j < d) : (A).act a j < d := by
    have g := t _ ((put_lt z F ..).mpr h)
    rwa [onLevels_put,put_lt] at g
  have h (n : ℕ) : kappa A a n < d := by
    induction n with
    | zero => exact l
    | succ n ih => exact w _ ih
  obtain ⟨n,v⟩ := orbit_cofinal a d
  exact (h n).not_ge v.le

theorem tail_raise {x : Stage z (X ⊕ₗ ℕ)} (h : ∃ y, tailMap z n y = x) (l : n ≤ i) :
    ∃ y, tailMap z i y = x := by
  induction i,l using Nat.le_induction with
  | base => exact h
  | succ i _ ih =>
    obtain ⟨a,p⟩ := ih
    exact ⟨_,(tail_step z _ _).trans p⟩

theorem late (x : Stage z (X ⊕ₗ ℕ)) (i : Height z X) :
    ∃ n y, i < threshold z X n ∧ tailMap z n y = x := by
  obtain ⟨k,b,t⟩ := tail_onto z x
  obtain ⟨m,l⟩ := unbounded z i
  obtain ⟨y,q⟩ := tail_raise z (n:=k) (x:=x) ⟨b,t⟩ (le_max_left k m)
  exact ⟨_,y,l.trans_le ((threshold_strict z).monotone (le_max_right ..)),q⟩

theorem tail_head (n : ℕ) :
    tailMap z n (point z (threshold z X n)) = head z (X ⊕ₗ ℕ) := by
  change tailMap z n (point z ((Shift).put ∅ (κ n))) = _
  rw [point_put,tail_place,head,← threshold_at z (endSupport (∅ : Finset X) n) 0,
    point_put,end_card,Finset.card_empty,Nat.zero_add,Nat.add_zero]

theorem tail_range (n : ℕ) (x : Stage z X) : block z x ∈ Set.range (tailMap z n) ↔
    height z x < threshold z X n := by
  constructor
  · rintro ⟨y,h⟩
    have m := inside_block z x
    rw [← h,head,← rank_lt_level,tail_below] at m
    have v := block_injective z ((block_eq z y m).trans h)
    exact v ▸ m
  exact fun m => ⟨x,(block_eq z x m).symm⟩

#print axioms crosses
#print axioms tail_raise
#print axioms late
#print axioms tail_head
#print axioms tail_range

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
