import LogicUnity.CrossRepo.JointPinsWellorderIterateGraph

/-!
# The successor square follows from the union of images of bounded graphs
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

/-- A successor in a linear iteration. The source and target of the
step have the same membership structure B. Both embed in the final
model E. Each point traverses the image of one bounded piece of the
original generating graph. -/
structure Successor (u : Ar) (B : Model.{u,v} ho) (E : Model.{u,w} ho) where
  pre : B.obj ↪ₑ[membership] E.obj
  post : B.obj ↪ₑ[membership] E.obj
  triangle : ∀ a, pre (B.leg a) = E.leg a
  across : ∀ b : B.obj, ∃ d c y, (H).Represents d c u.val ∧
    Mem b (B.point d).val ∧ RawValue ho (B.leg c) b y ∧ post y = pre b

namespace Successor
variable {u : (horizon ho).Arrow} (L : Successor u B E)

theorem across_any {d c} (s : (H).Represents d c u.val)
    {x y : B.obj} (m : Mem x (B.point d).val) (t : RawValue ho (B.leg c) x y) :
    L.post y = L.pre x := by
  obtain ⟨a,r,b,p,l,v,e⟩ := L.across x
  rw [B.overlap s p x m l y b t v,e]

theorem delayed (x : Space o) : L.post (B.leg (u.val x)) = E.leg x := by
  obtain ⟨d,m⟩ := (H).exhaustive x
  obtain ⟨c,s⟩ := Horizon.code u d
  refine (L.across_any s ((map_mem B.leg _ _).mp m) ?_).trans (L.triangle x)
  exact (map_raw ho B.leg _ _ _).mp ((raw_space ho _ _ _).mpr (s _ m))

noncomputable def left : B.Point ↪o E.Point :=
  Model.induced (B:=B) (C:=E) L.pre

noncomputable def right : B.Point ↪o E.Point :=
  Model.induced (B:=B) (C:=E) L.post

theorem initial (i : O) : L.left (B.point i) = E.point i :=
  Model.Point.ext (L.triangle _)

theorem before (c : Space o) (x : B.Point) :
    L.left (B.evaluate (B.leg c) x) = E.evaluate (E.leg c) (L.left x) := by
  exact (Model.induced_value (B:=B) (C:=E) L.pre _ x).trans
    (congrArg (fun r => E.evaluate r (L.left x)) (L.triangle c))

theorem after (c : Space o) (x : B.Point) :
    L.right (B.evaluate (B.leg (u.val c)) x) = E.evaluate (E.leg c) (L.right x) := by
  exact (Model.induced_value (B:=B) (C:=E) L.post _ x).trans
    (congrArg (fun r => E.evaluate r (L.right x)) (L.delayed c))

theorem connect {d c} (s : (H).Represents d c u.val) (x : B.Point)
    (l : L.left x < E.point d) : L.right (B.evaluate (B.leg c) x) = L.left x := by
  have m : x < B.point d := L.left.lt_iff_lt.mp (l.trans_eq (L.initial d).symm)
  exact Model.Point.ext (L.across_any s m (B.bounded s m))

def Later (Q : Successor u C E) := Set.range L.post ⊆ Set.range Q.pre

theorem later {Q : Successor u C E} (h : L.Later Q) :
    Set.range L.right ⊆ Set.range Q.left := by
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,v⟩ := h (Set.mem_range_self a.val)
  have l : Level ho (Q.pre b) := v.symm ▸ (L.right a).prop
  exact ⟨⟨b,(map_level ho Q.pre _).mpr l⟩,Model.Point.ext v⟩

end Successor

noncomputable def Successor.leg {z : (universeAlgebra ho).A}
    (L : Successor z.val B E) : StepLeg z E.finalLeg B.Point where
  pre := L.left
  post := L.right
  run c := B.evaluate (B.leg c)
  ready i := ⟨B.point i,L.initial i⟩
  before := L.before
  after := L.after
  connect _ _ h := L.connect h

#print axioms Successor.across_any
#print axioms Successor.delayed
#print axioms Successor.connect
#print axioms Successor.later
#print axioms Successor.leg

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration
