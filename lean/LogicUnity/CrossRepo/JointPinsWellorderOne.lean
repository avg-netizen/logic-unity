import LogicUnity.CrossRepo.JointPinsWellorderCanonical
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# A single well-order and a single interval suffice

The index order may be any uncountable well-order. In particular the
test can be made on the first uncountable ordinal without a measure.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

variable {Y : Type} [LinearOrder Y]
open Ordinal

abbrev FirstUncountable : Type := (Ordinal.omega (1 : Ordinal.{0})).ToType

theorem first_uncountable : Uncountable FirstUncountable := by
  rw [← Cardinal.aleph0_lt_mk_iff,FirstUncountable,Cardinal.mk_toType,Ordinal.card_omega]
  exact Cardinal.aleph0_lt_aleph_one

theorem countable_inside (Y X : Type) [LinearOrder Y] [WellFoundedLT Y] [Countable Y]
    [LinearOrder X] [WellFoundedLT X] [Uncountable X] : Nonempty (Y ↪o X) := by
  rcases le_total (typeLT Y) (typeLT X) with h|h
  · obtain ⟨e⟩ := type_le_iff'.mp h
    exact ⟨OrderEmbedding.ofStrictMono e (fun _ _ l => e.map_rel_iff.mpr l)⟩
  obtain ⟨e⟩ := type_le_iff'.mp h
  exact (not_countable e.injective.countable).elim

theorem one_order (z : D.A) (X : Type) [LinearOrder X] [WellFoundedLT X] [Uncountable X] :
    CountableTest z ↔ WellFounded (Less (X:=X) z) := by
  refine ⟨fun h => from_countable z h _,?_⟩
  intro h Y _ _ _
  obtain ⟨e⟩ := countable_inside Y X
  exact Subrelation.wf (fun {_ _} t => (less_map z e _ _).mpr t)
    (InvImage.wf (map e) h)

theorem one_iteration (z : D.A) (X : Type) [LinearOrder X] [WellFoundedLT X] [Uncountable X] :
    CountableTest z ↔ ShiftIteration.Iterable z X :=
  (one_order z X).trans (ShiftIteration.iterable_iff z X).symm

variable (L : Leveled)
local notation "D₀" => (initial L)
local notation "j₀" => (root L)

theorem push_gate (e : Y ↪o X) (i : ℕ) :
    onPoints (D:=D₀) j₀ e (gate L Y i) = gate L X i := by
  unfold gate onPoints levels
  rw [Insertion.push_put,Finset.map_empty]

noncomputable def push_band (e : Y ↪o X) : SecondBand L Y ↪o SecondBand L X := by
  let f := onPoints (D:=D₀) j₀ e
  have h : StrictMono f := push_strict _ _
  refine OrderEmbedding.ofStrictMono (fun a => ⟨f a.val,?_,?_⟩) (fun _ _ l => h l)
  · exact (push_gate L e 1).symm.trans_lt (h a.prop.1)
  exact (h a.prop.2).trans_eq (push_gate L e 2)

theorem one_band (X : Type) [LinearOrder X] [WellFoundedLT X] [Uncountable X] :
    CountableTest (D:=D₀) j₀ ↔ WellFoundedLT (SecondBand L X) := by
  constructor
  · intro h
    haveI : WellFoundedLT (Position (D:=D₀) j₀ X) :=
      (precise _).mpr ((one_order _ X).mp h)
    infer_instance
  rw [← single_iff L]
  intro h Y _ _ _
  haveI : WellFoundedLT (Y ⊕ₗ ℕ) :=
    ⟨Sum.lex_wf (wellFounded_lt (α:=Y)) (wellFounded_lt (α:=ℕ))⟩
  haveI : Countable (Y ⊕ₗ ℕ) := by change Countable (Y ⊕ ℕ); infer_instance
  obtain ⟨e⟩ := countable_inside (Y ⊕ₗ ℕ) X
  exact (push_band L e).strictMono.wellFoundedLT

theorem critical_one_iteration :
    Critical ↔ ∃ L : Leveled, ShiftIteration.Iterable (D:=initial L) (root L) FirstUncountable := by
  haveI := first_uncountable
  exact exists_congr fun L => one_iteration _ _

theorem critical_one_band :
    Critical ↔ ∃ L : Leveled, WellFoundedLT (SecondBand L FirstUncountable) := by
  haveI := first_uncountable
  exact exists_congr fun L => one_band L _

theorem tables_one_band :
    Tables ↔ ∃ L : Leveled, WellFoundedLT (SecondBand L FirstUncountable) :=
  critical_tables.symm.trans critical_one_band

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.one_order
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.one_iteration
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.one_band
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.critical_one_iteration
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.critical_one_band
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.tables_one_band
