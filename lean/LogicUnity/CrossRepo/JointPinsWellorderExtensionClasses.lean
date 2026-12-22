import LogicUnity.CrossRepo.JointPinsWellorderExtensionHeight

/-!
# Class images formed by union of the images of bounded parts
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

/-- The part of a subset of V_o below one rank. -/
noncomputable def sliceAt (T : Universe o) (d : O) : Space o :=
  ⟨T.val ∩ V_ d.val,mem_vonNeumann.mpr (lt_of_le_of_lt
    (ZFSet.rank_mono (y:=V_ d.val) (fun _ m => (mem_inter.mp m).2))
    ((rank_vonNeumann _).trans_lt d.prop))⟩

/-- The ordinary extension on classes by union of the images of bounded parts. -/
noncomputable def classImage (e : Space o → Space o) (T : Universe o) : Universe o :=
  ⟨ZFSet.sep (fun a => ∃ d, a ∈ (e (sliceAt T d)).val) (V_ o),by
    rw [Order.succ_eq_add_one,vonNeumann_add_one,mem_powerset]
    exact fun _ h => (mem_sep.mp h).1⟩

theorem slice_eval : Eval (sliceAt T d) s t ↔
    Acts T s t ∧ pair s.val t.val ∈ V_ d.val := mem_inter

theorem image_eval : Acts (classImage e T) s t ↔ ∃ d, Eval (e (sliceAt T d)) s t := by
  dsimp only [Acts,classImage,Eval]
  rw [mem_sep]
  refine ⟨And.right,?_⟩
  rintro ⟨d,m⟩
  exact ⟨lower («A»:=up (e (sliceAt T d))) m,d,m⟩

def levelRelation (T : Universe o) (a b : O) := Acts T (V a) (V b)

noncomputable def levelTable (R : O → O → Prop) : Universe o :=
  ⟨ZFSet.sep (fun t => ∃ a b, R a b ∧ t = pair (V a).val (V b).val) (V_ o),by
    rw [Order.succ_eq_add_one,vonNeumann_add_one,mem_powerset]
    exact fun _ h => (mem_sep.mp h).1⟩

theorem table_pair : Acts (levelTable R) s t →
    ∃ a b, R a b ∧ s = V a ∧ t = V b := by
  intro h
  dsimp only [Acts,levelTable] at h
  rw [mem_sep] at h
  obtain ⟨a,b,u,l⟩ := h.2
  exact ⟨a,b,u,Subtype.ext (pair_inj.mp l).1,Subtype.ext (pair_inj.mp l).2⟩

include ho in
theorem table_relation (R : O → O → Prop) : levelRelation (levelTable R) = R := by
  funext a b
  apply propext
  constructor
  · intro h
    obtain ⟨c,d,l,t,u⟩ := table_pair h
    rwa [(V).injective t,(V).injective u]
  intro h
  dsimp only [levelRelation,Acts,levelTable]
  rw [mem_sep]
  refine ⟨mem_vonNeumann.mpr ?_,a,b,h,rfl⟩
  have u : (pair (V a).val (V b).val).rank ≤ succ (succ (max a.val b.val)) :=
    pair_bound ((rank_vonNeumann _).trans_le (le_max_left ..))
      ((rank_vonNeumann _).trans_le (le_max_right ..))
  exact u.trans_lt (ho.succ_lt (ho.succ_lt (max_lt a.prop b.prop)))

#print axioms slice_eval
#print axioms image_eval
#print axioms table_pair
#print axioms table_relation

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
