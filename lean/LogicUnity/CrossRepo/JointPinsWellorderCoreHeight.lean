import LogicUnity.CrossRepo.JointPinsWellorderCoreRange
import LogicUnity.CrossRepo.JointPinsWellorderCoreSize

/-!
# Intrinsic comparisons have tight ordinal ranks below the next critical point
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


open Cardinal

theorem stage_bound (h : validAt) (n : ℕ) (t : State O) :
    stageRank h (κ n) t < chart (κ (n+1)) := by
  by_contra! w
  have e (a : Set.Iio (κ (n+1))) :
      ∃ s : {s : State O // FitsUnder (κ n) s}, stageRank h (κ n) s.val = chart a.val := by
    obtain ⟨s,u,v⟩ := stage_fill h ((chart_strict a.prop).trans_le w)
    exact ⟨⟨s,u.1⟩,v⟩
  choose f m using e
  have k : Function.Injective f := by
    intro a b t
    apply Subtype.ext
    apply chart_strict.injective
    rw [←m,←m,t]
  exact (states_small z n).not_ge (mk_le_of_injective k)

noncomputable def heightAt (h : validAt) (n : ℕ) (t : State O) :=
  (chart_fill (stage_bound z h n t).le).choose

theorem height_rank (h : validAt) (n : ℕ) (t : State O) :
    chart (heightAt z h n t) = stageRank h (κ n) t :=
  (chart_fill (stage_bound z h n t).le).choose_spec

theorem height_lt (h : validAt) (n : ℕ) (t : State O) : heightAt z h n t < κ (n+1) :=
  chart_strict.lt_iff_lt.mp ((height_rank z h n t).trans_lt (stage_bound z h n t))

theorem height_scale (h : validAt) (n : ℕ) : Scale L (κ n) (heightAt z h n) := by
  constructor
  · intro x y e
    apply chart_strict.lt_iff_lt.mp
    rw [height_rank,height_rank]
    exact stage_less h e
  intro x a t
  obtain ⟨s,u,v⟩ := stage_fill h ((chart_strict t).trans_eq (height_rank z h n _))
  exact ⟨s,u,chart_strict.injective ((height_rank z h n s).trans v)⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.stage_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.height_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.height_scale
