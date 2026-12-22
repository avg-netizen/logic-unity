import LogicUnity.CrossRepo.JointPinsWellorderExtensionNatural

/-!
# The natural image of a level relation has no edges away from levels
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

def OnLevels (T : Universe o) :=
  ∀ x y, Acts T x y → belongs (hierarchy o) x ∧ belongs (hierarchy o) y

theorem table_onLevels (R : O → O → Prop) : OnLevels (levelTable R) := by
  intro s t h
  obtain ⟨a,b,_,rfl,rfl⟩ := table_pair h
  exact ⟨in_hierarchy.mpr ⟨_,rfl⟩,in_hierarchy.mpr ⟨_,rfl⟩⟩

theorem OnLevels.image (h : OnLevels T) : OnLevels (classImage z.val.val T) := by
  intro s t r
  obtain ⟨d,v⟩ := image_eval.mp r
  let P (x : Unit → Space o) (y : Unit → Universe o) :=
    ∀ a b, Eval (x ()) a b → belongs (y ()) a ∧ belongs (y ()) b
  have p : Form P := by
    unfold P
    apply Form.allObj
    apply Form.allObj
    apply Form.imp (Form.eval _ _ _)
    exact Form.conj (Form.hold _ _) (Form.hold _ _)
  have w : P (fun _ => sliceAt T d) (fun _ => hierarchy o) :=
    fun _ _ t => h _ _ (slice_eval.mp t).1
  exact (Strong.form z.prop p (fun _ => sliceAt T d)).mp w s t v

theorem levelRelation_wf (h : WellFounded (Acts T)) : WellFounded (levelRelation T) :=
  InvImage.wf (V) h

theorem OnLevels.wf (h : OnLevels T) (t : WellFounded (levelRelation T)) :
    WellFounded (Acts T) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨f,v⟩
  choose g u using fun n => in_hierarchy.mp (h _ _ (v n)).2
  apply (wellFounded_iff_isEmpty_descending_chain.mp t).false
  refine ⟨g,fun n => ?_⟩
  change Acts T (V (g (n+1))) (V (g n))
  rw [u,u]
  exact v n

include ho in
theorem table_wf (R : O → O → Prop) :
    WellFounded (Acts (levelTable R)) ↔ WellFounded R := by
  have t : WellFounded (Acts (levelTable R)) ↔ WellFounded (levelRelation (levelTable R)) :=
    ⟨levelRelation_wf,(table_onLevels R).wf⟩
  rw [table_relation (ho:=ho)] at t
  exact t

theorem image_table_wf (R : O → O → Prop) :
    WellFounded (Acts (classImage z.val.val (levelTable R))) ↔ WellFounded (LiftRel z R) := by
  rw [←natural_table]
  exact ⟨levelRelation_wf,((table_onLevels R).image z).wf⟩

noncomputable def universalClass (B : PrefixData O ComparisonQuery) :=
  levelTable (challengeOrder z B)

theorem universalClass_wf (B : PrefixData O ComparisonQuery) :
    WellFounded (Acts (universalClass z B)) :=
  (table_wf (ho:=ho) _).mpr (challenge_wellOrder z B).wf

theorem universalClass_image (B : PrefixData O ComparisonQuery) :
    WellFounded (Acts (classImage z.val.val (universalClass z B))) ↔ Solvable act :=
  (image_table_wf z _).trans (challenge_iff z B)

def ClassPreservation (e : Space o → Space o) :=
  ∀ T : Universe o, WellFounded (Acts T) → WellFounded (Acts (classImage e T))

theorem of_class_preservation (h : ClassPreservation z.val.val) :
    PreservesWF z := by
  intro r u
  apply (image_table_wf z r).mp
  exact h _ ((table_wf (ho:=ho) r).mpr u)

theorem class_tests (ho : IsSuccPrelimit o) (e : RankEmbedding o) (m : MovesObject e)
    (h : ClassPreservation e) : Critical ∧ Tables :=
  ((of_class_preservation (generator ho e m) h).wo _).tests _

theorem one_class (ho : IsSuccPrelimit o) (e : RankEmbedding o) (m : MovesObject e) :
    ∃ T : Universe o, WellFounded (Acts T) ∧ OnLevels T ∧
      (WellFounded (Acts (classImage e T)) ↔ Solvable (Bounds.actions (universeAlgebra ho)
        (generator ho e m))) ∧ (WellFounded (Acts (classImage e T)) → Critical ∧ Tables) := by
  let g := generator ho e m
  obtain ⟨B⟩ := query_data g
  refine ⟨_,universalClass_wf g B,table_onLevels _,universalClass_image g B,fun h => ?_⟩
  have s := (universalClass_image g B).mp h
  exact ⟨s.critical,s.tables⟩

#print axioms universalClass_wf
#print axioms universalClass_image
#print axioms of_class_preservation
#print axioms class_tests
#print axioms one_class
#print axioms table_onLevels
#print axioms OnLevels.image
#print axioms OnLevels.wf
#print axioms table_wf
#print axioms image_table_wf

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
