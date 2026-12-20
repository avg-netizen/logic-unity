import LogicUnity.CrossRepo.JointPinsWellorderCoreWeakWords

/-!
# An exact criterion allowing equal costs at adjacent labels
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

local notation "large" => Seed z (κ 0)
variable {φ ψ : Set.Iio o → Set.Iio o}
variable {G : Set.Iio o → Set.Iio o → Set.Iio o}

open Reindex
variable {σ : ℕ → ℕ}
variable {w : List ℕ}
variable {y : ℕ → Set.Iio o}
local notation "γ" => RealizeAbstractTables.gamma A z

def UnsplitDrop (y : ℕ → O) (l i : ℕ) :=
  ∃ w, (γ) l < ground z w ((γ) i) ∧ ¬Separates z (y l) (ground z w (y i))

theorem unsplit_of_rounded (h : CriticalDrop z (hullRound z ∘ y) l i) :
    UnsplitDrop z y l i := by
  obtain ⟨w,t,v⟩ := h
  refine ⟨_,t,fun e => ?_⟩
  exact ((separates_iff z).mp e).not_ge ((hullRound_word z _ _).trans_eq v.symm)

theorem WeakCopy.unsplitTest (t : WeakCopy z L y) (m : Monotone y)
    (q : WellFounded (UnsplitDrop z y)) : validAt :=
  (t.rounded z).tieTest z ((hullRound_mono z).comp m) (fun _ => (hullRound_spec z _).2)
    (Subrelation.wf (fun {_ _} => unsplit_of_rounded z) q)

theorem Placement.no_unsplit (t : Placement z L y) (i l : ℕ) : ¬UnsplitDrop z y l i := by
  rintro ⟨w,b,h⟩
  have s : WeakCopy z L y := ⟨t.action⟩
  exact h ⟨_,(t.inside i).word z w,s.strict z t.strict b,le_rfl⟩

def NoDescent (L : Leveled) :=
  ∃ y, WeakCopy z L y ∧ Monotone y ∧ WellFounded (UnsplitDrop z y)

theorem noDescent_iff : NoDescent z L ↔ validAt := by
  constructor
  · rintro ⟨_,t,m,q⟩
    exact t.unsplitTest z m q
  intro h
  have s := (exact_anchor z h).place z
  exact ⟨_,⟨s.action⟩,s.strict.monotone,⟨fun i =>
    ⟨i,fun l v => (s.no_unsplit z i l v).elim⟩⟩⟩

theorem critical_noDescent : Critical ↔ ∃ L, NoDescent z L := by
  simp only [Critical,noDescent_iff]

theorem tables_noDescent : Tables ↔ ∃ L, NoDescent z L :=
  critical_tables.symm.trans (critical_noDescent z)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.WeakCopy.unsplitTest
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.noDescent_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.critical_noDescent
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tables_noDescent
