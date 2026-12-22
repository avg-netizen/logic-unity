import LogicUnity.CrossRepo.JointPinsWellorderIterateTransitive

/-!
# The transitive collapse of any model with a cofinal first leg
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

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
variable (B : Model.{u,v} ho)

def Extensional (P : Type*) [membership.Structure P] :=
  ∀ x y : P, (∀ z, Mem z x ↔ Mem z y) → x = y

theorem extensional : Extensional B.obj := by
  have h : Shared (fun _ : Empty → Space o => Extensional (Space o))
      (fun _ : Empty → B.obj => Extensional B.obj) := by
    unfold Extensional
    apply Shared.all
    apply Shared.all
    apply Shared.imp _ (Shared.eq _ _)
    apply Shared.all
    exact Shared.iff (Shared.member _ _) (Shared.member _ _)
  apply (h.transfer B.leg Empty.elim).mp
  intro x y e
  apply Subtype.ext
  apply ZFSet.ext
  intro a
  constructor
  · intro t
    exact (e ⟨a,(isTransitive_vonNeumann o).subset_of_mem x.prop t⟩).mp t
  intro t
  exact (e ⟨a,(isTransitive_vonNeumann o).subset_of_mem y.prop t⟩).mpr t

def Bounded (ho : IsSuccPrelimit o) (P : Type*) [membership.Structure P] :=
  ∀ x : P, ∃ y, Level ho y ∧ ∀ z, Level ho z → Mem y z → Mem x z

theorem bounded : Bounded ho B.obj := by
  have h : Shared (fun _ : Empty → Space o => Bounded ho (Space o))
      (fun _ : Empty → B.obj => Bounded ho B.obj) := by
    unfold Bounded
    apply Shared.all
    apply Shared.ex
    apply Shared.conj (Shared.level ho _)
    apply Shared.all
    apply Shared.imp (Shared.level ho _)
    exact Shared.imp (Shared.member _ _) (Shared.member _ _)
  apply (h.transfer B.leg Empty.elim).mp
  intro x
  obtain ⟨i,w⟩ := (H).exhaustive x
  refine ⟨_,level_point ho i,?_⟩
  intro y l m
  obtain ⟨d,rfl⟩ := (level_space ho _).mp l
  exact (H).increasing (((H).ordinal i d).mp m).le w

theorem above (x : B.obj) : ∃ d, Mem x (B.leg (V d)) := by
  obtain ⟨y,l,r⟩ := bounded B x
  obtain ⟨d,p⟩ := B.cofinal y l
  exact ⟨d,r _ ((map_level ho B.leg _).mp (level_point ho d)) p⟩

noncomputable def collapse : B.obj → ZFSet.{v} :=
  B.wf.fix (C:=fun _ => ZFSet.{v}) fun x f =>
    ZFSet.range (fun y : {y : B.obj // Mem y x} => f y.val y.prop)

theorem mem_collapse (s : ZFSet.{v}) (x : B.obj) :
    s ∈ collapse B x ↔ ∃ y, Mem y x ∧ collapse B y = s := by
  rw [collapse,WellFounded.fix_eq,ZFSet.mem_range]
  exact ⟨fun ⟨y,h⟩ => ⟨y.val,y.prop,h⟩,fun ⟨y,t,h⟩ => ⟨⟨y,t⟩,h⟩⟩

theorem collapse_inj : Function.Injective (collapse B) := by
  intro x
  induction x using B.wf.induction with
  | h x ih =>
    intro y e
    apply extensional B
    intro a
    constructor
    · intro t
      have m := (mem_collapse B _ x).mpr ⟨a,t,rfl⟩
      rw [e] at m
      obtain ⟨b,w,q⟩ := (mem_collapse B _ _).mp m
      exact ih a t q.symm ▸ w
    intro t
    have m := (mem_collapse B _ y).mpr ⟨a,t,rfl⟩
    rw [← e] at m
    obtain ⟨b,w,q⟩ := (mem_collapse B _ _).mp m
    exact ih b w q ▸ w

theorem collapse_mem (x y : B.obj) : collapse B x ∈ collapse B y ↔ Mem x y := by
  rw [mem_collapse]
  exact ⟨fun ⟨_,m,h⟩ => collapse_inj B h ▸ m,fun m => ⟨x,m,rfl⟩⟩

noncomputable def world : World.{v} where
  carrier := ZFSet.range (collapse B)
  transitive := by
    intro s t x m
    obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp t
    obtain ⟨a,_,rfl⟩ := (mem_collapse B _ _).mp m
    exact ZFSet.mem_range_self a

noncomputable def node (x : B.obj) : (world B).Elem :=
  ⟨collapse B x,ZFSet.mem_range_self x⟩

theorem node_bijective : Function.Bijective (node B) := by
  constructor
  · exact fun _ _ e => collapse_inj B (congrArg World.Elem.val e)
  intro x
  obtain ⟨y,h⟩ := ZFSet.mem_range.mp x.prop
  exact ⟨y,World.Elem.ext h⟩

noncomputable def iso : B.obj ≃[membership] (world B).Elem where
  toEquiv := Equiv.ofBijective (node B) (node_bijective B)
  map_fun' f _ := Empty.elim f
  map_rel' := by
    intro n r x
    cases r
    refine (collapse_mem B (x 0) (x 1)).trans ?_
    simp only [Mem,FullForm.memAtom,Formula.realize_rel]
    apply Iff.of_eq
    congr 1
    funext i
    fin_cases i <;> rfl

#print axioms extensional
#print axioms bounded
#print axioms above
#print axioms mem_collapse
#print axioms collapse_inj
#print axioms collapse_mem
#print axioms world
#print axioms node_bijective
#print axioms iso

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
