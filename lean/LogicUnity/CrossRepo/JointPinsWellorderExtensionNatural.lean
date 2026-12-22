import LogicUnity.CrossRepo.JointPinsWellorderExtensionClasses

/-!
# The image of a relation agrees with its two-coordinate test on every pair of levels
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
open Bounds Windows Terms
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)
local notation "act" => Bounds.actions A z
variable {a b d p q x y : Set.Iio o} {i k n : ℕ}
variable {f g : Set.Iio o → Set.Iio o} {R : Set.Iio o → Set.Iio o → Prop}
variable {T : Universe o} {e : Space o → Space o}
variable {s t : Space o}
local notation "Main" => Strong.initial (a := z.val) z.prop

theorem eval_image (d : O) [Nonempty (Set.Iio d)]
    (p q : Set.Iio ((j) d)) (s : Space o) :
    Eval (z.val.val s) (V p.val) (V q.val) ↔
      (Main d).Large {u | Eval s (V (u p).val) (V (u q).val)} := by
  letI : Nonempty (Set.Iio ((j) d)) := ⟨p⟩
  let c : Frame o (Set.Iio ((j) d)) :=
    ⟨Fin 3,inferInstance,![.inl s,.inr p,.inr q],
      fun v _ => Eval (v 0) (v 1) (v 2),Form.eval _ _ _⟩
  exact (Main d).criterion z.prop c

theorem lift_to_image (h : LiftRel z (levelRelation T) x y) :
    levelRelation (classImage z.val.val T) x y := by
  obtain ⟨d,l,p,q,rfl,rfl,m⟩ := h
  let b : O := ⟨succ (succ (succ d.val)),ho.succ_lt (ho.succ_lt (ho.succ_lt d.prop))⟩
  apply image_eval.mpr
  refine ⟨b,(eval_image z d p q _).mpr ?_⟩
  apply m.mono
  intro u r
  apply slice_eval.mpr
  refine ⟨r,mem_vonNeumann.mpr ?_⟩
  have le (t : Set.Iio d) : (V t.val).val.rank ≤ d.val :=
    (rank_vonNeumann _).trans_le (show t.val.val ≤ d.val from t.prop.le)
  exact (pair_bound (le _) (le _)).trans_lt (Order.lt_succ _)

theorem image_to_lift (h : levelRelation (classImage z.val.val T) x y) :
    LiftRel z (levelRelation T) x y := by
  obtain ⟨b,l⟩ := image_eval.mp h
  obtain ⟨n,r⟩ := orbit_cofinal z (max x y)
  letI : Nonempty (Set.Iio (κ n)) := ⟨⟨_,r⟩⟩
  have e := r.trans_le (Horizon.index_strict z.val).le_apply
  let p : Set.Iio ((j) (κ n)) := ⟨x,(le_max_left ..).trans_lt e⟩
  let q : Set.Iio ((j) (κ n)) := ⟨y,(le_max_right ..).trans_lt e⟩
  refine ⟨κ n,inferInstance,p,q,rfl,rfl,?_⟩
  exact ((eval_image z _ p q _).mp l).mono fun _ u => (slice_eval.mp u).1

theorem natural_image (T : Universe o) :
    levelRelation (classImage z.val.val T) = LiftRel z (levelRelation T) :=
  funext fun _ => funext fun _ => propext ⟨image_to_lift z,lift_to_image z⟩

theorem natural_table (R : O → O → Prop) :
    levelRelation (classImage z.val.val (levelTable R)) = LiftRel z R := by
  rw [natural_image,table_relation (ho:=ho)]

#print axioms eval_image
#print axioms lift_to_image
#print axioms image_to_lift
#print axioms natural_image
#print axioms natural_table

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
