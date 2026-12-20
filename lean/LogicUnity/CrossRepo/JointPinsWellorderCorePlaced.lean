import LogicUnity.CrossRepo.JointPinsWellorderCoreRows

/-!
# Choosing compatible pullbacks on the entire first critical interval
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


structure Placement (L : Leveled) (y : ℕ → O) : Prop where
  strict : StrictMono y
  inside : ∀ n, InHull z (y n)
  action : ∀ i n, y (@Limit.step (initial L) (root L) i n) ≤ (U) i (y n)

structure Scheduled (L : Leveled) (y : ℕ → O) (χ : O → O) : Prop extends Placement z L y where
  test : ∀ d < c₀, ∀ F, Earlier d F → Passes z (pool z y χ F) (χ d)
  agree : large (fun x => χ x = x)

theorem Placement.scheduled (t : Placement z L y) : ∃ χ, Scheduled z L y χ := by
  let P := fun χ F => Passes z (pool z y χ F)
  have h : LocalTests z P := by
    refine ⟨fun _ _ => large_passes z (pool_small z _ _ _),?_⟩
    intro f g G l
    have e : pool z y f G = pool z y g G := by
      unfold pool
      apply congrArg Set.iUnion
      funext s
      rw [lower_eq z y (F:=s.val) (χ:=f) (τ:=g)
        (fun i m => l i (Finset.mem_powerset.mp s.prop m))]
    exact congrArg (Passes z) e
  obtain ⟨f,r,v⟩ := h.choose z
  exact ⟨f,t,r,v⟩

theorem Scheduled.inside_row (h : Scheduled z L y χ) (t : Earlier (c₀) F) (i : ℕ) :
    InHull z (row F i) := by
  induction F using Finset.induction_on_max with
  | empty => rw [lower_empty]; exact h.inside _
  | insert a F m ih =>
    rw [lower_insert z _ _ m]
    have l := t _ (Finset.mem_insert_self ..)
    exact (ih (t.sub (Finset.subset_insert ..))).produced z (h.test a l F m).low

theorem Scheduled.row_strict (h : Scheduled z L y χ) (t : Earlier (c₀) F) :
    StrictMono (row F) := by
  induction F using Finset.induction_on_max with
  | empty => intro a b u; rw [lower_empty,lower_empty]; exact h.strict u
  | insert d F v ih =>
    intro a b u
    rw [lower_insert z _ _ v,lower_insert z _ _ v]
    have l := t _ (Finset.mem_insert_self ..)
    have e := t.sub (Finset.subset_insert d F)
    exact (h.test _ l _ v).monotone _ (pool_row z _ _ (Finset.Subset.refl _) _)
      (h.inside_row z e _) _ (pool_row z _ _ (Finset.Subset.refl _) _)
      (h.inside_row z e _) (ih e u)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Placement.scheduled
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scheduled.inside_row
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scheduled.row_strict
