import LogicUnity.CrossRepo.JointPinsWellorderIterateModel

/-!
# Application of codes and transport along any membership elementary map
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {I K : Type}
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
variable {B : Model.{u,v} ho} {C : Model.{u,w} ho} {E : Model.{u,t} ho}

def Functional (ho : IsSuccPrelimit o) (M : Type*) [membership.Structure M] :=
  ∀ (c x : M), Level ho x → ∃ y, Level ho y ∧ Run ho c x y ∧ ∀ b, Run ho c x b → y = b

theorem Shared.functional (ho : IsSuccPrelimit o) :
    Shared (fun _ : I → M => Functional ho M) (fun _ : I → N => Functional ho N) := by
  unfold Functional
  apply Shared.all
  apply Shared.all
  apply Shared.imp (Shared.level ho _)
  apply Shared.ex
  apply Shared.conj (Shared.level ho _)
  apply Shared.conj (Shared.run ho _ _ _)
  apply Shared.all
  exact Shared.imp (Shared.run ho _ _ _) (Shared.eq _ _)

theorem functional_space (ho : IsSuccPrelimit o) : Functional ho (Space o) := by
  intro c x l
  obtain ⟨y,r,t⟩ := run_total ho c x l
  exact ⟨y,r,t,fun _ u => run_unique ho t u⟩

namespace Model

theorem functional (B : Model ho) : Functional ho B.obj :=
  ((Shared.functional (I:=Empty) ho).transfer B.leg Empty.elim).mp (functional_space ho)

noncomputable def evaluate (B : Model ho) (c : B.obj) (x : B.Point) : B.Point :=
  ⟨(B.functional c x.val x.prop).choose,(B.functional c x.val x.prop).choose_spec.1⟩

theorem run (c : B.obj) (x : B.Point) : Run ho c x.val (B.evaluate c x).val :=
  (B.functional c x.val x.prop).choose_spec.2.1

theorem value {c : B.obj} {x y : B.Point} (t : Run ho c x.val y.val) :
    B.evaluate c x = y :=
  Point.ext ((B.functional c x.val x.prop).choose_spec.2.2 _ t)

theorem original (B : Model ho) {c : Space o} {i k : O} (t : read c (V i) = V k) :
    B.evaluate (B.leg c) (B.point i) = B.point k :=
  value ((map_run ho B.leg _ _ _).mp (run_at ho t))

noncomputable def induced (e : B.obj ↪ₑ[membership] C.obj) : B.Point ↪o C.Point :=
  OrderEmbedding.ofStrictMono
    (fun x => (⟨e x.val,(map_level ho e _).mp x.prop⟩ : C.Point))
    (fun _ _ h => (map_mem e _ _).mp h)

theorem induced_value (e : B.obj ↪ₑ[membership] C.obj) (c : B.obj) (x : B.Point) :
    induced (B:=B) (C:=C) e (B.evaluate c x) = C.evaluate (e c) (induced e x) :=
  (value ((map_run ho e _ _ _).mp (run c x))).symm

end Model

#print axioms Shared.functional
#print axioms Model.functional
#print axioms Model.run
#print axioms Model.value
#print axioms Model.original
#print axioms Model.induced_value

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration
