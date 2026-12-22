import LogicUnity.CrossRepo.JointPinsWellorderIterateRead

/-!
# The derived order of levels in a well-founded membership model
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

/-- A well-founded membership structure with a cofinal elementary map
from the original rank. Cofinality is used only on interpreted levels. -/
structure Model (ho : IsSuccPrelimit o) where
  obj : Type v
  [str : membership.Structure obj]
  leg : Space o ↪ₑ[membership] obj
  cofinal : ∀ x, Level ho x → ∃ i : O, Mem x (leg (V i))
  wf : WellFounded (@Mem obj str)

attribute [instance] Model.str

namespace Model
variable (B : Model.{u,v} ho)

structure Point (B : Model ho) where
  val : B.obj
  prop : Level ho val

theorem Point.ext {B : Model ho} {x y : B.Point} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

def Rel (x y : B.Point) := Mem x.val y.val

variable (ho)

def Total (M : Type*) [membership.Structure M] :=
  ∀ x y : M, Level ho x → Level ho y → ¬Mem x y → ¬Mem y x → x = y

theorem Shared.total :
    Shared (M:=M) (N:=N) (fun _ : I → M => Total ho M) (fun _ => Total ho N) := by
  unfold Total
  apply Shared.all
  apply Shared.all
  apply Shared.imp (Shared.level ho _)
  apply Shared.imp (Shared.level ho _)
  apply Shared.imp (Shared.neg (Shared.member _ _))
  exact Shared.imp (Shared.neg (Shared.member _ _)) (Shared.eq _ _)

theorem total_space : Total ho (Space o) := by
  intro x y a b p q
  obtain ⟨i,rfl⟩ := (level_space ho _).mp a
  obtain ⟨k,rfl⟩ := (level_space ho _).mp b
  have t : i = k := le_antisymm
    (le_of_not_gt fun r => q ((H).ordinal .. |>.mpr r))
    (le_of_not_gt fun r => p ((H).ordinal .. |>.mpr r))
  rw [t]

variable {ho}

theorem total : Total ho B.obj :=
  ((Shared.total (I:=Empty) ho).transfer B.leg Empty.elim).mp (total_space ho)

theorem ordered : IsWellOrder B.Point B.Rel where
  wf := InvImage.wf Point.val B.wf
  trichotomous a b u v := Point.ext (B.total _ _ a.prop b.prop u v)

noncomputable instance : LinearOrder B.Point :=
  @IsWellOrder.linearOrder _ B.Rel B.ordered

instance : WellFoundedLT B.Point := ⟨B.ordered.wf⟩

noncomputable def point (i : O) : B.Point :=
  ⟨B.leg (V i),(map_level ho B.leg _).mp (level_point ho i)⟩

theorem point_strict : StrictMono B.point :=
  fun _ _ l => (map_mem B.leg _ _).mp ((H).ordinal .. |>.mpr l)

end Model

#print axioms Model.total
#print axioms Model.ordered
#print axioms Model.point_strict

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration
