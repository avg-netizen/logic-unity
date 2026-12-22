import LogicUnity.CrossRepo.JointPinsWellorderDirectGap

/-!
# Inserting a point rules out a gap straddling its critical point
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
local notation "C" => universeComp ho
local notation "B" => movers z
local notation "R" => Self ho
local notation "jumps" => motions («B»:=universeAlgebra ho) z
open AppDyadicCritical RealizeAbstractTables RealizeLaverLists
open RealizeClosedShifts
open CardinalGap.Ground.Segment.Rank
variable (L : Leveled)
local notation "P" => position (Subtype.val z) (Subtype.prop z)
local notation "Sys" => RealizeClosedShifts.system L
local notation "Ops" => RealizeClosedShifts.compositions L
local notation "Gen" => gen L
local notation "Slots" => Stages.levels («D»:=Sys) Gen
local notation "Actives" => Stages.arrows («D»:=Sys) Gen
local notation "S" => Position («D»:=Sys) Gen
local notation "T" => Stages.Arrow («D»:=Sys) Gen
local notation "hts" => ordinals z
local notation "Shift" => ordinals z X
variable {i j n : ℕ} {d : Set.Iio o}

noncomputable def orbitSlot (n : ℕ) := RealizeClosedShifts.cut (uWord Sys Gen n)

theorem orbit_position (n : ℕ) : P (orbitSlot L n) = κ n := by
  rw [orbitSlot,← Completion.arrow_crit,← u_eval,Completion.term_lift,u_eval,crit_uWord]

noncomputable def threshold (X : Type) [LinearOrder X] (n : ℕ) :=
  (ordinals z X).put ∅ (κ n)

theorem threshold_at (F : Finset X) (n : ℕ) :
    (Shift).put F (κ (F.card+n)) = threshold z X n := by
  induction F using Finset.induction_on with
  | empty => rw [Finset.card_empty,Nat.zero_add]; rfl
  | insert a F h ih =>
    have t := Stages.jump_put (heights z) h (κ (F.card+n))
    change (Shift).put _ ((A).act (D (pos F a)) (κ (F.card+n))) = _ at t
    rw [orbit_shift,if_neg ((limit_pos F a).trans (Nat.le_add_right _ n)).not_gt] at t
    rw [Finset.card_insert_of_notMem h,Nat.add_right_comm]
    exact t.trans ih

theorem below_threshold (F : Finset X) (d : O) :
    (Shift).put F d < threshold z X 0 ↔ d < κ F.card := by
  rw [← threshold_at z F,put_lt,Nat.add_zero]

theorem fresh_level (h : a ∉ F) (d : O) :
    (Shift).send F (insert a F) d = (A).act (D (pos F a)) d := by
  rw [Insertion.action_eq,Finset.union_idempotent,if_neg h,Diagram.self]
  rfl

theorem fresh_slot (h : a ∉ F) (i : ℕ) :
    (Slots X).send F (insert a F) i = Limit.step («D»:=Sys) Gen (pos F a) i := by
  rw [Insertion.action_eq,Finset.union_idempotent,if_neg h,Diagram.self]
  rfl

theorem fresh_cross (h : a ∉ F) (t : Stays z L F i d) (e : κ (pos F a) ≤ P i) :
    κ (pos F a) ≤ d := by
  let k := pos F a
  have m : orbitSlot L k < (Slots X).send F (insert a F) i := by
    apply (position_strict z.val z.prop).lt_iff_lt.mp
    rw [orbit_position,fresh_slot L h,slot_step]
    have v := (A).crit_lt (D k)
    rw [crit_uWord] at v
    exact v.trans_le (((A).act_strictMono _).monotone e)
  have u := t.2 _ (Finset.subset_insert a F) _ m
  rw [orbit_position,fresh_level z h] at u
  by_contra! l
  rw [(A).crit_fix _ _ (by rw [crit_uWord]; exact l)] at u
  exact l.not_ge u

theorem no_cross (h : a ∉ F) (t : Stays z L F i d) :
    d < κ (pos F a) ↔ P i < κ (pos F a) :=
  ⟨fun l => lt_of_not_ge fun e => l.not_ge (fresh_cross z L h t e),t.1.trans⟩

theorem no_gap_above (h : ∀ b ∈ F, b < a) (t : Stays z L F i d) :
    d < κ F.card ↔ P i < κ F.card := by
  rw [← max_pos h]
  exact no_cross z L (max_fresh h) t

theorem after [NoMaxOrder X] [Nonempty X] (F : Finset X) : ∃ a, ∀ b ∈ F, b < a := by
  obtain ⟨x,h⟩ := F.finite_toSet.bddAbove
  obtain ⟨y,t⟩ := exists_gt x
  exact ⟨y,fun _ m => lt_of_le_of_lt (h m) t⟩

theorem no_threshold_gap [NoMaxOrder X] [Nonempty X] :
    IsEmpty (Gap (slot z L (X:=X)) ((Slots X).put ∅ (orbitSlot L 0))) := by
  constructor
  rintro ⟨x,h⟩
  obtain ⟨F,d,rfl⟩ := (Shift).full x
  rw [← (Slots X).move (Finset.empty_subset F)] at h
  have t := (stays_iff z L _ _ _).mpr h
  obtain ⟨a,v⟩ := after F
  have c : P ((Slots X).send ∅ F (orbitSlot L 0)) = κ F.card := by
    apply (level_strict z F).injective
    rw [← slot_put z L,(Slots X).move (Finset.empty_subset _),slot_put,orbit_position]
    exact (threshold_at z F 0).symm
  exact lt_irrefl _ ((no_gap_above z L v t).mp (t.1.trans_eq c) |>.trans_eq c.symm)

#print axioms orbit_position
#print axioms threshold_at
#print axioms below_threshold
#print axioms fresh_level
#print axioms fresh_slot
#print axioms fresh_cross
#print axioms no_cross
#print axioms no_gap_above
#print axioms no_threshold_gap

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
