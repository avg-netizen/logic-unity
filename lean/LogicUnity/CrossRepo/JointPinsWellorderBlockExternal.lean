import LogicUnity.CrossRepo.JointPinsWellorderBlockWords

/-!
# The extension fixes the earlier transitive set and its restriction has no graph in the later set
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions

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
open RealizeAbstractRestriction
variable {n i j k : ℕ}
local notation "Y₀" => X ⊕ₗ ℕ
local notation "W₀" => Stage z (X ⊕ₗ ℕ)
local notation "G₀" => Stage z X

variable {z} (s : Sound z X) (t : Sound z (X ⊕ₗ ℕ))

theorem collapse_edge (r x y : Stage z X) :
    Edge r x y ↔ ZFSet.pair (collapse s.model x) (collapse s.model y) ∈ collapse s.model r :=
  (map_edge (iso s.model).toElementaryEmbedding r x y).trans ⟨actual_edge,
    World.edge (s:=node s.model r) (x:=node s.model x) (y:=node s.model y)⟩

theorem graph_edge (u : Move z X) (x y : Stage z X) :
    ZFSet.pair (collapse s.model x) (collapse s.model y) ∈ s.graph u ↔ action z u x = y := by
  have h := s.graph_iff u (node s.model x) (node s.model y)
  rw [s.at_node,(node_bijective s.model).1.eq_iff] at h
  exact h

theorem graph_outside (u : Move z X) :
    s.graph u ∉ (world t.model).carrier := by
  intro h
  obtain ⟨r,p⟩ := ZFSet.mem_range.mp h
  apply no_restriction z u r
  intro x y
  rw [collapse_edge t,block_collapse s t,block_collapse s t,p,graph_edge]

theorem pieces_inside (u : Move z X) (i : Height z X) :
    collapse s.model (cut z u i) ∈ (world t.model).carrier :=
  (world t.model).transitive.subset_of_mem (earlier_member s t) (ZFSet.mem_range_self _)

variable {u : Move z X}
noncomputable def actual (h : Admits z u) :
    (world t.model).Elem ↪ₑ[membership] (world t.model).Elem := through t.model t.model (extend h)

theorem actual_old (h : Admits z u) (x : (world s.model).Elem) :
    actual t h (earlier_inclusion s t x) = earlier_inclusion s t (s.mover u x) := by
  obtain ⟨a,rfl⟩ := (node_bijective s.model).2 x
  rw [s.at_node]
  have e (y : Stage z X) :
      earlier_inclusion s t (node s.model y) = node t.model (block z y) :=
    through_node («B»:=s.model) (E:=t.model) (blockLeg z) y
  rw [e,e]
  exact (through_node («B»:=t.model) (E:=t.model) (extend h) (block z a)).trans
    (congrArg (node t.model) (extend_old h _))

theorem actual_fixes (h : Admits z u) :
    (actual t h ⟨_,earlier_member s t⟩).val = (world s.model).carrier := by
  have e : (⟨_,earlier_member s t⟩ : (world t.model).Elem) =
      node t.model (head z (X ⊕ₗ ℕ)) := World.Elem.ext (earlier_rank s t).symm
  have w : actual t h (node t.model (head z (X ⊕ₗ ℕ))) =
      node t.model (extend h (head z (X ⊕ₗ ℕ))) :=
    through_node («B»:=t.model) (E:=t.model) (extend h) _
  rw [e,w,extend_head]
  exact earlier_rank s t

theorem actual_restriction (h : Admits z u) (p : ZFSet.{u+1}) :
    p ∈ s.graph u ↔ ∃ x : (world s.model).Elem,
      p = ZFSet.pair x.val (actual t h (earlier_inclusion s t x)).val := by
  rw [Sound.graph,ZFSet.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨node s.model x,?_⟩
    rw [actual_old,inclusion_value,s.at_node]
    rfl
  rintro ⟨x,rfl⟩
  obtain ⟨a,rfl⟩ := (node_bijective s.model).2 x
  refine ⟨a,?_⟩
  rw [actual_old,inclusion_value,s.at_node]
  rfl

#print axioms collapse_edge
#print axioms graph_edge
#print axioms graph_outside
#print axioms pieces_inside
#print axioms actual
#print axioms actual_old
#print axioms actual_fixes
#print axioms actual_restriction

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions
