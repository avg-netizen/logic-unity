import LogicUnity.CrossRepo.JointPinsWellorderDirectMarker

/-!
# Full initial segments at each earlier step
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

theorem drop_end (h : ∀ y ∈ F, y < b) {x : Space o} (l : ht x < κ F.card) :
    place z (insert b F) x = place z F x := by
  have t := place_move z (Finset.subset_insert b F) x
  have e : (D F.card).val.val x = x := by
    apply Strong.below_obj (a:=(D F.card).val) (D F.card).prop
    change Mem x (V ((A).crit (D F.card)))
    rw [crit_uWord]
    exact ht_lt.mp l
  rwa [fresh_send z (max_fresh h),max_pos h,e] at t

theorem truncate (a : X) (F : Finset X) (x : Space o) (l : ht x < κ (pos F a)) :
    place z (F.filter (· < a)) x = place z F x := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert b F w ih =>
    rcases lt_or_ge b a with t|t
    · rw [Finset.filter_eq_self.mpr]
      intro y m
      rcases Finset.mem_insert.mp m with rfl|m
      · exact t
      exact (w _ m).trans t
    rw [pos_left t] at l
    rw [Finset.filter_insert,if_neg t.not_gt,drop_end z w
      (l.trans_le ((kappa_strictMono A z).monotone (limit_pos F a))),ih l]

theorem contains (a : X) (x : Stage z X) (l : height z x < marker z a) :
    ∃ y : Stage z (Set.Iio a), pre z a y = x := by
  obtain ⟨F,u,rfl⟩ := place_full z x
  rw [height_place,below_marker] at l
  have h : ∀ b ∈ F.filter (· < a), b < a := fun _ w => (Finset.mem_filter.mp w).2
  obtain ⟨G,e⟩ := scope_full h
  exact ⟨place z G u,by rw [pre_place,e,truncate z a _ _ l]⟩

theorem at_prefix (a : X) (x : Stage z (Set.Iio a)) :
    height z (pre z a x) < marker z a ↔ height z x < threshold z (Set.Iio a) 0 := by
  obtain ⟨F,u,rfl⟩ := place_full z x
  rw [pre_place,height_place,height_place,below_marker,max_pos (scope_small a F),
    below_threshold,show (scope a F).card = F.card from Finset.card_map _]

theorem prefix_point (a : X) (i : Height z X) (l : i < marker z a) :
    ∃ j : Height z (Set.Iio a), pre z a (point z j) = point z i := by
  have m : height z (point z i) < marker z a := by rw [retract z i];exact l
  obtain ⟨x,e⟩ := contains z a _ m
  have t : Level ho x := (map_level ho (pre z a) x).mpr
    (by rw [e];exact (level_at z).mpr ⟨i,rfl⟩)
  obtain ⟨j,rfl⟩ := (level_at z).mp t
  exact ⟨_,e⟩

theorem point_push (a : X) (i : Height z (Set.Iio a)) :
    pre z a (point z i) = point z ((heights z).push (inclusion a) i) := by
  obtain ⟨F,d,rfl⟩ := (ordinals z (Set.Iio a)).full i
  rw [point_put,pre_place,Insertion.push_put,point_put]
  rfl

theorem height_push (e : X ↪o Y) : StrictMono ((heights z).push e) := by
  intro x y
  obtain ⟨F,d,i,rfl,rfl⟩ := (Shift).together (Shift) x y
  rw [Insertion.push_put,Insertion.push_put,put_lt,put_lt]
  exact id

theorem initial (a : X) (i : Height z X) (l : i < marker z a) :
    ∃ j : Height z (Set.Iio a), (heights z).push (inclusion a) j = i := by
  obtain ⟨j,e⟩ := prefix_point z _ _ l
  rw [point_push] at e
  exact ⟨j,(retract z).injective e⟩

#print axioms drop_end
#print axioms truncate
#print axioms contains
#print axioms at_prefix
#print axioms prefix_point
#print axioms point_push
#print axioms height_push
#print axioms initial

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
