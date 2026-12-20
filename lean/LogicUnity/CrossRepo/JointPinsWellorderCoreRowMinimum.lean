import LogicUnity.CrossRepo.JointPinsWellorderCoreScheduledAction

/-!
# Every scheduled row dominates the intrinsic rank over the first interval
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


theorem Earlier.union (u : Earlier d F) (v : Earlier d G) : Earlier d (F ∪ G) := by
  intro a h
  exact (Finset.mem_union.mp h).elim (u a) (v a)

theorem Scheduled.add_le (h : Scheduled z L y χ) (w : Earlier (c₀) s.1) (v : d < c₀) :
    row (addAt s d).1 (addAt s d).2 ≤ row s.1 s.2 := by
  obtain ⟨F,n⟩ := s
  by_cases t : d ∈ F
  · rw [Limit.present _ t]
  rw [Limit.fresh _ t]
  exact h.splice z w v t _

theorem Scheduled.grow_le (h : Scheduled z L y χ) (w : Earlier (c₀) s.1)
    (v : Earlier (c₀) F) : row (growAt F s).1 (growAt F s).2 ≤ row s.1 s.2 := by
  induction F using Finset.induction_on with
  | empty => rw [Limit.empty]
  | insert a F _ ih =>
    have e := v.sub (Finset.subset_insert a F)
    have t : Earlier (c₀) (growAt F s).1 := by rw [Limit.support]; exact e.union w
    erw [Limit.insert_any]
    exact (h.add_le z t (v _ (Finset.mem_insert_self ..))).trans (ih e)

theorem Scheduled.minimum (h : Scheduled z L y χ) (u : Scale L (c₀) u₀)
    (t : Earlier (c₀) s.1) : u₀ s ≤ row s.1 s.2 := by
  suffices ∀ a, ∀ s : State O, Earlier (c₀) s.1 → row s.1 s.2 = a → u₀ s ≤ a from
    this _ s t rfl
  intro a
  induction a using (wellFounded_lt (α:=O)).induction with
  | h a ih =>
    rintro s t rfl
    by_contra! b
    obtain ⟨p,⟨e,m⟩,w⟩ := u.tight b
    let F := p.1 ∪ s.1
    have v : Earlier (c₀) F := Earlier.union e t
    have q : Earlier (c₀) (growAt F p).1 := by rw [Limit.support]; exact v.union e
    have r : row (growAt F p).1 (growAt F p).2 < row s.1 s.2 := by
      refine lt_of_lt_of_le ?_ (h.grow_le z t v)
      erw [Limit.support,Limit.support,Finset.union_eq_left.mpr
        (show p.1 ⊆ F from Finset.subset_union_left),Finset.union_eq_left.mpr
        (show s.1 ⊆ F from Finset.subset_union_right)]
      exact h.row_strict z v m
    have a' := ih _ r _ q rfl
    rw [u.twin (Limit.twin_grow _ F p),w] at a'
    exact r.not_ge a'


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scheduled.add_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scheduled.grow_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scheduled.minimum
