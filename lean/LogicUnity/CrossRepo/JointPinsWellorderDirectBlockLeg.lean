import LogicUnity.CrossRepo.JointPinsWellorderDirectBlock

/-!
# The recovered copy is elementary in the entire terminal model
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
local notation "Shift" => ordinals z X
variable {i j n : ℕ} {d : Set.Iio o}
open RealizeAbstractRestriction
local notation "Y₀" => X ⊕ₗ ℕ

theorem block_family {I : Type*} [Finite I] (x : I → Stage z X) :
    ∃ n, block z ∘ x = tailMap z n ∘ x := by
  letI := Fintype.ofFinite I
  choose i t using fun k => unbounded z (height z (x k))
  let n := Finset.univ.sup i
  exact ⟨n,funext fun k => block_eq z _ ((t k).trans_le ((threshold_strict z).monotone
    (show i k ≤ n from Finset.le_sup (f:=i) (Finset.mem_univ k))))⟩

noncomputable def blockLeg : Stage z X ↪ₑ[membership] Stage z (X ⊕ₗ ℕ) where
  toFun := block z
  map_formula' := by
    intro n φ x
    obtain ⟨k,e⟩ := block_family z x
    rw [e]
    exact (tailMap z k).map_formula φ x

theorem block_initial (x : Stage z X) (y : Stage z (X ⊕ₗ ℕ)) :
    Mem y (block z x) ↔ ∃ w, Mem w x ∧ block z w = y := by
  constructor
  · intro h
    obtain ⟨w,rfl⟩ := transitive_range z h (Set.mem_range_self x)
    exact ⟨w,(block_mem z w x).mp h,rfl⟩
  rintro ⟨w,t,rfl⟩
  exact (block_mem z w x).mpr t

variable {z}
theorem block_collapse (s : Sound z X) (t : Sound z (X ⊕ₗ ℕ)) (x : Stage z X) :
    collapse t.model (block z x) = collapse s.model x := by
  induction x using s.induction with
  | h x ih =>
    apply ZFSet.ext
    intro a
    rw [mem_collapse,mem_collapse]
    constructor
    · rintro ⟨y,m,rfl⟩
      obtain ⟨w,h,rfl⟩ := (block_initial z x y).mp m
      exact ⟨w,h,(ih _ h).symm⟩
    rintro ⟨w,h,rfl⟩
    exact ⟨_,(block_mem z w x).mpr h,ih _ h⟩

theorem earlier_rank (s : Sound z X) (t : Sound z (X ⊕ₗ ℕ)) :
    collapse t.model (head z (X ⊕ₗ ℕ)) = (world s.model).carrier := by
  apply ZFSet.ext
  intro a
  rw [mem_collapse]
  change _ ↔ a ∈ ZFSet.range (collapse s.model)
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨y,m,rfl⟩
    obtain ⟨x,rfl⟩ := (block_range z y).mpr m
    exact ⟨x,(block_collapse s t x).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,inside_block z x,block_collapse s t x⟩

theorem earlier_member (s : Sound z X) (t : Sound z (X ⊕ₗ ℕ)) :
    (world s.model).carrier ∈ (world t.model).carrier :=
  ZFSet.mem_range.mpr ⟨_,earlier_rank s t⟩

noncomputable def earlier_inclusion (s : Sound z X) (t : Sound z (X ⊕ₗ ℕ)) :
    (world s.model).Elem ↪ₑ[membership] (world t.model).Elem :=
  through s.model t.model (blockLeg z)

theorem inclusion_value (s : Sound z X) (t : Sound z (X ⊕ₗ ℕ)) (x : (world s.model).Elem) :
    (earlier_inclusion s t x).val = x.val := by
  obtain ⟨a,rfl⟩ := (iso s.model).surjective x
  exact (congrArg World.Elem.val (through_node (B:=s.model) (E:=t.model) (blockLeg z) a)).trans
    (block_collapse s t a)

#print axioms block_family
#print axioms blockLeg
#print axioms block_initial
#print axioms block_collapse
#print axioms earlier_rank
#print axioms earlier_member
#print axioms earlier_inclusion
#print axioms inclusion_value

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
