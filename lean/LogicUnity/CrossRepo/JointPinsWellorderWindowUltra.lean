import LogicUnity.CrossRepo.JointPinsWellorderWindowPartition
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# One ultrafilter retaining the first obstruction

The complements of negligible sets form a proper filter. Any
ultrafilter extending it concentrates on strict edges and every
one of its sets still forces the original lower bound.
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


local notation "ceil" => upper z
local notation "back" => inverse z

local notation "PAdd" => Ordinal.IsPrincipal (· + ·)

variable {i l : ℕ} {y : ℕ → Set.Iio o}
variable {F G : ℕ → ℕ → Prop}
local notation "shifted" => Bounds.tail (Bounds.actions A z)

variable {W : Ultrafilter (ℕ × ℕ)}
local notation "Edges" => Set (ℕ × ℕ)

theorem no_empty (v : a < p) (R : Bounds.Problem) (i : ℕ)
    (w : ∀ l s, R.lt l s → ¬F l s) : ¬Forces z R i p F := by
  intro m
  exact v.not_ge (m (fun _ => a)
    ⟨fun _ _ _ => le_rfl,fun _ _ e t => (w _ _ e t).elim,
      fun k _ _ _ => ((A).act_strictMono (D (k+1))).le_apply⟩)

def dualFilter (R : Bounds.Problem) (i : ℕ) (v : a < p) (b : PAdd p.val) :
    Filter (ℕ × ℕ) where
  sets := {S | ¬Forces z R i p (fun l s => (l,s) ∉ S)}
  univ_sets := no_empty z v R i (fun _ _ _ t => t trivial)
  sets_of_superset := fun u e t => u (Forces.mono z t (fun _ _ _ m h => m (e h)))
  inter_sets := by
    intro S T u w t
    have r : Forces z R i p (fun l s => (l,s) ∉ S ∨ (l,s) ∉ T) := by
      refine t.mono z ?_
      intro _ _ _ h
      exact or_iff_not_imp_left.mpr (fun y => fun k => h ⟨not_not.mp y,k⟩)
    exact ((Forces.union z b).mp r).elim u w

structure Rigid (R : Bounds.Problem) (i : ℕ) (p : O) (W : Ultrafilter (ℕ × ℕ)) : Prop where
  strict : {e | R.lt e.1 e.2} ∈ W
  forces : ∀ S ∈ W, Forces z R i p (fun l s => (l,s) ∈ S)

theorem rigid (u : ∀ y, R.Solves shifted y → p ≤ y i) (v : a < p) (b : PAdd p.val) :
    ∃ W, Rigid z R i p W := by
  let D' := dualFilter z R i v b
  haveI : D'.NeBot := by
    refine ⟨fun t => ?_⟩
    have r := Filter.empty_mem_iff_bot.mpr t
    exact r (fun _ m => u _ ⟨fun _ _ e => m.selected _ _ e (fun h => h),m.moves⟩)
  obtain ⟨W,h⟩ := Ultrafilter.exists_le D'
  refine ⟨W,h (no_empty z v R i (fun _ _ e t => t e)),?_⟩
  intro S t
  by_contra r
  have w : Sᶜ ∈ D' := by
    intro m
    exact r (m.mono z (fun _ _ _ e => not_not.mp e))
  exact (Ultrafilter.compl_notMem_iff.mpr t) (h w)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.dualFilter
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.rigid
