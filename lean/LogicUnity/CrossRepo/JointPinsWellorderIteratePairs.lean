import LogicUnity.CrossRepo.JointPinsWellorderIterateWorld

/-!
# Literal graph edges suffice for the image of a bounded restriction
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

namespace World
variable {B : World.{u}} {s x y : B.Elem}

theorem pair_set (e : s.val = {x.val,y.val}) : PairSet s x y := by
  intro a
  rw [mem,e,ZFSet.mem_pair]
  exact or_congr ⟨Elem.ext,congrArg Elem.val⟩ ⟨Elem.ext,congrArg Elem.val⟩

theorem edge (t : ZFSet.pair x.val y.val ∈ s.val) : Edge s x y := by
  let p : B.Elem := ⟨_,B.transitive.subset_of_mem s.prop t⟩
  have u : ({x.val} : ZFSet) ∈ p.val := ZFSet.mem_pair.mpr (.inl rfl)
  have v : ({x.val,y.val} : ZFSet) ∈ p.val := ZFSet.mem_pair.mpr (.inr rfl)
  let b : B.Elem := ⟨_,B.transitive.subset_of_mem p.prop u⟩
  let d : B.Elem := ⟨_,B.transitive.subset_of_mem p.prop v⟩
  refine ⟨p,⟨b,d,pair_set ?_,pair_set rfl,pair_set rfl⟩,t⟩
  change ({x.val} : ZFSet) = {x.val,x.val}
  simp

end World

variable (u : (horizon ho).Arrow)

/-- The set of ordered pairs of u on V_i. -/
noncomputable def graphAt (i : O) : Space o := by
  let X := {x : Space o // x.val ∈ (V i).val}
  let f := fun x : X => ZFSet.pair x.val.val (u.val x.val).val
  refine ⟨ZFSet.range f,mem_vonNeumann.mpr ?_⟩
  let d := max i (Horizon.index u i)
  have l : (ZFSet.range f).rank ≤ succ (succ (succ d.val)) := by
    apply rank_le_iff.mpr
    intro a e
    obtain ⟨x,rfl⟩ := mem_range.mp e
    have m : x.val.val.rank < i.val := mem_vonNeumann.mp x.prop
    have v : (u.val x.val).val ∈ (V (Horizon.index u i)).val := by
      change (H).inside (u.val x.val) ((H).point (Horizon.index u i))
      rw [point_index]
      exact (Logical.member u.prop.1 _ _).mp x.prop
    exact (pair_bound (r:=d.val) (m.le.trans (show i ≤ d from le_max_left ..))
      ((mem_vonNeumann.mp v).le.trans (show Horizon.index u i ≤ d from le_max_right ..))).trans_lt
        (lt_succ _)
  exact l.trans_lt (ho.succ_lt (ho.succ_lt (ho.succ_lt d.prop)))

theorem graphAt_iff {x y : Space o} (i : O) :
    Eval (graphAt u i) x y ↔ x.val ∈ (V i).val ∧ u.val x = y := by
  dsimp only [Eval,graphAt]
  rw [mem_range]
  constructor
  · rintro ⟨a,t⟩
    have b : a.val = x := Subtype.ext (pair_inj.mp t).1
    subst x
    exact ⟨a.prop,Subtype.ext (pair_inj.mp t).2⟩
  rintro ⟨m,rfl⟩
  exact ⟨⟨x,m⟩,rfl⟩

theorem graphAt_code (i : O) : (H).Represents i (graphAt u i) u.val :=
  fun _ h => read_eq ((graphAt_iff u i).mpr ⟨h,rfl⟩)
    (fun _ t => ((graphAt_iff u i).mp t).2.symm)

theorem graphAt_value {B : World.{v}} (e : Space o ↪ₑ[membership] B.Elem)
    {i : O} {x y : B.Elem} (h : ZFSet.pair x.val y.val ∈ (e (graphAt u i)).val) :
    RawValue ho (e (graphAt u i)) x y := by
  have t : Shared
      (fun c : Unit → Space o => ∀ a b, Edge (c ()) a b → RawValue ho (c ()) a b)
      (fun c : Unit → B.Elem => ∀ a b, Edge (c ()) a b → RawValue ho (c ()) a b) := by
    apply Shared.all
    apply Shared.all
    exact Shared.imp (Shared.edge _ _ _) (Shared.raw ho _ _ _)
  have r : ∀ a b, Edge (graphAt u i) a b → RawValue ho (graphAt u i) a b := by
    intro a b l
    obtain ⟨p,rfl⟩ := (graphAt_iff u _).mp (edge_space.mp l)
    exact (raw_space ho _ _ _).mpr (graphAt_code u i _ p)
  exact (t.transfer e (fun _ => graphAt u i)).mp r _ _ (World.edge h)

theorem graphAt_domain {B : World.{v}} (e : Space o ↪ₑ[membership] B.Elem)
    {i : O} {x y : B.Elem} (h : ZFSet.pair x.val y.val ∈ (e (graphAt u i)).val) :
    x.val ∈ (e (V i)).val := by
  have t : Shared
      (fun c : Fin 2 → Space o => ∀ a b, Edge (c 0) a b → Mem a (c 1))
      (fun c : Fin 2 → B.Elem => ∀ a b, Edge (c 0) a b → Mem a (c 1)) := by
    apply Shared.all
    apply Shared.all
    exact Shared.imp (Shared.edge _ _ _) (Shared.member _ _)
  have r : ∀ a b, Edge (graphAt u i) a b → Mem a (V i) :=
    fun _ _ l => ((graphAt_iff u _).mp (edge_space.mp l)).1
  exact (t.transfer e ![graphAt u i,V i]).mp r _ _ (World.edge h)

#print axioms graphAt_domain
#print axioms World.edge
#print axioms graphAt_iff
#print axioms graphAt_code
#print axioms graphAt_value

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration
