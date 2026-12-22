import LogicUnity.CrossRepo.JointPinsWellorderDirectStep
import LogicUnity.CrossRepo.JointPinsFullLimitStageWindow

/-!
# Transported bounded graphs and all shifted generators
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

noncomputable abbrev movers (X : Type) [LinearOrder X] := (motions (B:=A) z).diagram X

theorem send_code {u : (universeAlgebra ho).A} {r : Space o} {d : Set.Iio o}
    (h : (H).Represents d r u.val.val) (F G : Finset X) :
    (H).Represents ((ordinals z X).send F G d) (send z F G r)
      ((movers z X).send F G u).val.val := by
  change (H).Represents (((heights z).diagram X).send F G d)
    (((objects z).diagram X).send F G r) ((((motions (B:=A) z).diagram X).send F G u).val.val)
  induction G using Finset.induction_on with
  | empty =>
    simp only [Insertion.diagram,Insertion.empty]
    exact h
  | insert a G _ ih =>
    rw [Insertion.action_eq,Insertion.action_eq,Insertion.action_eq]
    split
    · exact ih
    exact represented (D (pos (G ∪ F) a)).val ((movers z X).send F G u).val _ _ ih

theorem send_shift (G : Finset X) (n : ℕ) :
    (movers z X).send ∅ G (D n) = D (G.card + n) := by
  induction G using Finset.induction_on with
  | empty => simp [movers,Insertion.diagram]
  | insert a G h ih =>
    rw [Insertion.action_eq,Finset.union_empty,if_neg h,ih,Finset.card_insert_of_notMem h,
      Nat.add_right_comm]
    exact Products.Abstract.jj z ((Finset.card_filter_le G (· < a)).trans (Nat.le_add_right ..))

theorem shift_code {r : Space o} {d : Set.Iio o} {i : ℕ}
    (h : (H).Represents d r (D i).val.val) (F : Finset X) :
    (H).Represents ((ordinals z X).send ∅ F d) (send z ∅ F r) (D (F.card + i)).val.val := by
  have b := send_code z (u:=D i) h ∅ F
  rwa [send_shift] at b

theorem value {r : Space o} {d : Set.Iio o} {i : ℕ} (h : (H).Represents d r (D i).val.val)
    (F : Finset X) (x : Space o) (t : Mem x (send z ∅ F (V d))) :
    RawValue ho (place z ∅ r) (place z F x) (place z F ((D (F.card + i)).val.val x)) := by
  rw [send_point] at t
  rw [← place_move z (Finset.empty_subset F) r,← map_raw,raw_space]
  exact shift_code z h F _ t

theorem across (a : X) (b : Stage z (Set.Iio a)) :
    ∃ d c y, (H).Represents d c z.val.val ∧ Mem b (place z ∅ (V d)) ∧
      RawValue ho (place z ∅ c) b y ∧ post z a y = pre z a b := by
  obtain ⟨F,x,rfl⟩ := place_full z b
  obtain ⟨d,t⟩ := bound z F x
  obtain ⟨c,h⟩ := Horizon.code z.val d
  refine ⟨d,c,_,h,?_,value z (i:=0) h F x t,place_last z a F x⟩
  rw [← place_move z (Finset.empty_subset F) (V d)]
  exact (map_mem _ _ _).mp t

#print axioms send_code
#print axioms send_shift
#print axioms shift_code
#print axioms value
#print axioms across

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
