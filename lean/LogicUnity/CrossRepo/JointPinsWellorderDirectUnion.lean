import LogicUnity.CrossRepo.JointPinsWellorderDirectRestriction

/-!
# Literal union of the images of the restrictions in the collapsed set
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "C" => universeComp ho
local notation "B" => movers z
local notation "R" => Self ho
local notation "jumps" => motions («B»:=universeAlgebra ho) z

noncomputable def cut (u : Move z X) (i : Height z X) : Stage z X :=
  (has_restriction z u i).choose

theorem cut_spec (u : Move z X) (i : Height z X) : Restriction z u i (cut z u i) :=
  (has_restriction z u i).choose_spec

theorem enough (x : Stage z X) : ∃ i : Height z X, height z x < i := by
  obtain ⟨d,m⟩ := cofinal z x
  exact ⟨(ordinals z X).put ∅ d,(rank_lt_level z _ _).mpr (by rw [point_put]; exact m)⟩

variable {z}
namespace Sound
variable (s : Sound z X)

noncomputable def mover (u : Move z X) :
    (world s.model).Elem ↪ₑ[membership] (world s.model).Elem :=
  through s.model s.model (elementary z u)

theorem at_node (u : Move z X) (x : Stage z X) :
    s.mover u (node s.model x) = node s.model (action z u x) :=
  through_node («B»:=s.model) (E:=s.model) (elementary z u) x

include s in
theorem unique_cut {u : Move z X} {i : Height z X} {r : Stage z X} (h : Restriction z u i r) :
    cut z u i = r := by
  apply collapse_inj s.model
  exact ZFSet.ext fun p => (literal s (cut_spec z u i) p).trans (literal s h p).symm

include s in
theorem image_cut (u v : Move z X) (i : Height z X) :
    cut z (application z u v) (onLevels z u i) = action z u (cut z v i) :=
  s.unique_cut (restrict_app z u v (cut_spec z _ _))

noncomputable def graph (u : Move z X) : ZFSet.{u+1} :=
  ZFSet.range fun x : Stage z X => ZFSet.pair (collapse s.model x)
    (collapse s.model (action z u x))

theorem graph_iff (u : Move z X) (x y : (world s.model).Elem) :
    ZFSet.pair x.val y.val ∈ s.graph u ↔ s.mover u x = y := by
  obtain ⟨a,rfl⟩ := (node_bijective s.model).2 x
  rw [graph,ZFSet.mem_range,at_node]
  constructor
  · rintro ⟨b,t⟩
    have v : b = a := collapse_inj s.model (ZFSet.pair_inj.mp t).1
    subst b
    exact World.Elem.ext (ZFSet.pair_inj.mp t).2
  rintro rfl
  exact ⟨a,rfl⟩

theorem union (u v : Move z X) :
    s.graph (application z u v) =
      ZFSet.sUnion (ZFSet.range fun i : Height z X =>
        (s.mover u (node s.model (cut z v i))).val) := by
  apply ZFSet.ext
  intro p
  rw [graph,ZFSet.mem_range,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨i,l⟩ := enough z x
    refine ⟨(s.mover u (node s.model (cut z v i))).val,ZFSet.mem_range.mpr ⟨i,rfl⟩,?_⟩
    rw [at_node]
    exact (literal s (restrict_app z u v (cut_spec z v i)) _).mpr
      ⟨x,l.trans_le (weakly_above z u i),rfl⟩
  rintro ⟨r,h,t⟩
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
  rw [at_node] at t
  obtain ⟨x,_,e⟩ := (literal s (restrict_app z u v (cut_spec z v i)) _).mp t
  exact ⟨x,e.symm⟩

end Sound

#print axioms cut_spec
#print axioms enough
#print axioms Sound.at_node
#print axioms Sound.unique_cut
#print axioms Sound.image_cut
#print axioms Sound.graph_iff
#print axioms Sound.union

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
