import LogicUnity.CrossRepo.JointPinsWellorderCoreRebaseSet

/-!
# The compressed copy is pointwise least even among the weak placements
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


variable {i l m r : ℕ}
variable {f g : Set.Iio o → Set.Iio o}
local notation "c₀" => κ 0
local notation "c₁" => κ 1

local notation "CoreOrd" => {a : Set.Iio o // Core z a}

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}

local notation "boundedAt" => @Limit.Bounded (Set.Iio o) (initial L) (root L)
local notation "twinAt" => @Limit.Twin (Set.Iio o) _ (initial L) (root L)
local notation "pointAt" => @Limit.single (Set.Iio o) (initial L) (root L)
variable {F G : Finset (Set.Iio o)}

local notation "large" => Seed z (κ 0)
variable {χ τ : Set.Iio o → Set.Iio o}
variable {T : Finset (Set.Iio o) → Set.Iio o → Prop}

variable {Q : (Set.Iio o → Set.Iio o) → Finset (Set.Iio o) → Set.Iio o → Prop}
variable {y : ℕ → Set.Iio o}

local notation "row" => lowerRow z y χ

local notation "growAt" => @Limit.grow (Set.Iio o) _ (initial L) (root L)
local notation "addAt" => @Limit.add (Set.Iio o) _ (initial L) (root L)


theorem Scheduled.bound (h : Scheduled z L y χ) (w : validAt) (v : Earlier (c₀) F)
    (n i : ℕ) : heightAt z w n (F ∪ Limit.prior (κ) n,i) ≤ row F i := by
  induction n generalizing F with
  | zero =>
    have e : Limit.prior (κ) 0 = ∅ := by simp [Limit.prior]
    rw [e,Finset.union_empty]
    exact h.minimum z (height_scale z w 0) (s:=(F,i)) v
  | succ n ih =>
    have r := rebase_height z w v n i
    have t := (h.inside_row z v i).value z
    apply (r.le z t).mpr
    refine ((base_seed z).both z (h.agree.both z (v.largeSet z))).mono z ?_
    rintro x ⟨l,b,m⟩
    have u := ih (v.insert l)
    rw [lower_insert z _ _ m,b] at u
    exact u

theorem Placement.test (m : Placement z L y) : validAt := by
  apply (core_copy_iff z).mp
  refine ⟨y,m.strict,?_,m.action⟩
  intro i
  obtain ⟨n,b⟩ := m.inside i
  exact ⟨n,b.layer z⟩

theorem ExactCore.place (h : ExactCore z L y) : Placement z L y :=
  ⟨h.strict,fun i => ⟨_,h.depth i⟩,fun k i => (h.action k i).le⟩

theorem Placement.above (p : Placement z L y) (w : validAt) (i : ℕ) :
    anchorHeight z w i ≤ y i := by
  obtain ⟨χ,h⟩ := p.scheduled z
  have r := h.bound z w (F:=∅) (fun _ t => (Finset.notMem_empty _ t).elim)
    (width L i) i
  rw [lower_empty,Finset.empty_union] at r
  exact r

theorem anchor_least (w : validAt) :
    IsLeast {y | Placement z L y} (anchorHeight z w) :=
  ⟨(exact_anchor z w).place z,fun _ h => Placement.above z h w⟩

theorem least_iff : (∃ y, Compressed z L y ∧ IsLeast {g | Placement z L g} y) ↔ validAt :=
  ⟨by rintro ⟨_,_,t⟩; exact Placement.test z t.1,
    fun w => ⟨_,compressed_anchor z w,anchor_least z w⟩⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scheduled.bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Placement.above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.anchor_least
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.least_iff
