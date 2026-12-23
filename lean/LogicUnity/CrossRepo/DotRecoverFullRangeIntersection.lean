import LogicUnity.CrossRepo.JointPinsWellorderPieceObject

namespace LogicUnity.CrossRepo.DotRecoverFullRangeIntersection
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
local notation "Hor" => horizon ho
local notation "Lev" => levels o
local notation "O" => Set.Iio o

/-- Exact inverse-image reflection for an arbitrary binary
application on all rank objects. The reverse direction is
elementarity of the left factor, not a range inclusion. -/
theorem reflect_object_range (a b : Self ho) (x : Space o) :
    a.val.val x ∈ Set.range ((A).app a b).val.val ↔ x∈Set.range b.val.val := by
  constructor
  · rintro ⟨y,E⟩
    obtain ⟨d,h⟩ := (Hor).exhaustive y
    obtain ⟨c,t⟩ := Horizon.code b.val d
    have p : objMem y (a.val.val (Lev d)) := by
      change (Hor).inside y (a.val.val ((Hor).point d))
      rw [←point_index a.val]
      exact (Hor).increasing (Horizon.index_strict a.val).le_apply h
    have p' : (Hor).inside y ((Hor).point (Horizon.index a.val d)) := by
      rw [point_index a.val]
      exact p
    have e : Hierarchy.read (a.val.val c) y = ((A).app a b).val.val y :=
      Horizon.represented a.val b.val d c t y p'
    obtain ⟨u,U,F⟩ := (reflect_read a c (Lev d) x).mpr ⟨y,p,e.trans E⟩
    exact ⟨u,(t u U).symm.trans F⟩
  · rintro ⟨y,rfl⟩
    exact ⟨a.val.val y,(Horizon.represented a.val b.val).intertwine y⟩

/-- The same reflection on ordinals; a preimage object is an
ordinal level by elementary reflection of hierarchy membership. -/
theorem reflect_ordinal_range (a b : Self ho) (x : O) :
    (A).act a x ∈ Set.range ((A).act ((A).app a b)) ↔ x∈Set.range ((A).act b) := by
  constructor
  · rintro ⟨y,E⟩
    have X : ((A).app a b).val.val (Lev y)=a.val.val (Lev x) := by
      change ((A).app a b).val.val ((Hor).point y)=a.val.val ((Hor).point x)
      rw [←point_index,←point_index]
      exact congrArg (levels o) E
    obtain ⟨u,U⟩ := (reflect_object_range a b (Lev x)).mp ⟨Lev y,X⟩
    have Q : belongs (hierarchy o) (b.val.val u) := by rw [U];exact in_hierarchy.mpr ⟨x,rfl⟩
    have Q' : belongs (hierarchy o) u :=
      (Strong.form b.prop (Form.hold () (0:Fin 1)) ![u]).mpr Q
    obtain ⟨s,rfl⟩ := in_hierarchy.mp Q'
    change b.val.val ((Hor).point s)=Lev x at U
    rw [←point_index] at U
    exact ⟨s,(levels o).injective U⟩
  · rintro ⟨y,rfl⟩
    exact ⟨(A).act a y,(A).act_app a b y⟩

/-- Exact lattice law: the intersection of the left factor's
range with the application's range is the composition's range. -/
theorem range_inter (a b : Self ho) :
    Set.range ((A).act a) ∩ Set.range ((A).act ((A).app a b)) =
      Set.range ((A).act ((C).comp a b)) := by
  ext x
  constructor
  · rintro ⟨⟨y,rfl⟩,H⟩
    obtain ⟨t,rfl⟩ := (reflect_ordinal_range a b y).mp H
    exact ⟨t,by rw [(C).act_comp]⟩
  · rintro ⟨y,rfl⟩
    rw [(C).act_comp]
    exact ⟨⟨(A).act b y,rfl⟩,(reflect_ordinal_range a b ((A).act b y)).mpr ⟨y,rfl⟩⟩

/-- Simultaneous pullback of arbitrary positive and negative
range facts along an actual left application. -/
theorem range_family (a : Self ho) {ι : Type*} (b : ι→Self ho) (x : O)
    (P : ι→Prop) :
    (∀ i,(A).act a x∈Set.range ((A).act ((A).app a (b i)))↔P i) ↔
      ∀ i,x∈Set.range ((A).act (b i))↔P i := by
  simp only [reflect_ordinal_range]


/-- Equalizer test on ordinal points. This is the exact interface
used by the abstract localization theorem. -/
theorem selfApp_range (a : Self ho) (x : O) :
    x∈Set.range ((A).act a) ↔ (A).act a x=(A).act ((A).app a a) x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ((A).act_app a a y).symm
  · intro E
    have R : a.val.val (levels o x)=((A).app a a).val.val (levels o x) := by
      change a.val.val ((horizon ho).point x)=((A).app a a).val.val ((horizon ho).point x)
      rw [←point_index,←point_index]
      exact congrArg (levels o) E
    obtain ⟨b,H⟩ := (same_read_iff a (levels o x)).mp R
    have V : belongs (hierarchy o) (a.val.val b) := by rw [H];exact in_hierarchy.mpr ⟨x,rfl⟩
    have V' : belongs (hierarchy o) b := (Strong.form a.prop (Form.hold () (0:Fin 1)) ![b]).mpr V
    obtain ⟨y,rfl⟩ := in_hierarchy.mp V'
    change a.val.val ((horizon ho).point y)=levels o x at H
    rw [←point_index] at H
    exact ⟨y,(levels o).injective H⟩

#print axioms selfApp_range
#print axioms reflect_object_range
#print axioms reflect_ordinal_range
#print axioms range_inter
#print axioms range_family
end LogicUnity.CrossRepo.DotRecoverFullRangeIntersection
