import LogicUnity.CrossRepo.JointPinsWellorderCoreArithmetic
import LogicUnity.CrossRepo.JointPinsWellorderCoreMissed
import LogicUnity.CrossRepo.JointPinsWellorderWindowBlockAction
import LogicUnity.CrossRepo.JointPinsWellorderWindowPad

/-!
# Padding equal hull values by an arbitrary countable family of ranks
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

theorem low_ranks (r : ℕ → Ordinal.{0}) : ∃ v : ℕ → O,
    (∀ i, v i < c₀) ∧ ∀ i l, v i < v l ↔ r i < r l := by
  obtain ⟨Y,t,h,c,w,e⟩ := records (fun _ => c₀) r
  let a : O := ⟨0,(kappa_pos z 0).trans (c₀).prop⟩
  obtain ⟨F,m⟩ := starts (Y:=Y) z a
  refine ⟨F ∘ w,fun i => m.below (Gap_remote z (critical_gap z 0)) (kappa_pos z 0) _,?_⟩
  intro i l
  rw [Function.comp_apply,Function.comp_apply,m.strict.lt_iff_lt,←e,keys_lt]
  simp

theorem pad_inside (h : ∀ i, InHull z (y i)) (r : ℕ → Ordinal.{0}) :
    ∃ g : ℕ → O, (∀ i, InHull z (g i)) ∧
      (∀ i l, y l ≤ y i → (y l = y i → r l < r i) → g l < g i) ∧
      (∀ k i l, y l ≤ (U) k (y i) → (y l = (U) k (y i) → r l ≤ r i) →
        g l ≤ (U) k (g i)) := by
  obtain ⟨v,b,e⟩ := low_ranks z r
  have m (i) := (b i).trans (kappa_strictMono A z (show 0 < 0+2 by decide))
  refine ⟨fun i => block z 0 (y i) (v i),?_,?_,?_⟩
  · exact fun i => ((InHull.orbit z _).mul z (h i)).add z ⟨0,b i⟩
  · intro i l t w
    rcases t.eq_or_lt with u|u
    · dsimp only
      rw [u]
      exact block_strict z _ _ ((e _ _).mpr (w u))
    exact block_lt z (m _) u _
  intro k i l t w
  apply block_move z (m _) t
  intro u
  exact (le_of_not_gt fun d => (w u).not_gt ((e _ _).mp d)).trans
    ((A).act_strictMono (D k)).le_apply


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.low_ranks
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.pad_inside
