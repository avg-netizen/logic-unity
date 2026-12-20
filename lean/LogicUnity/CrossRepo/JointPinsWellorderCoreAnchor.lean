import LogicUnity.CrossRepo.JointPinsWellorderCorePrefix

/-!
# Canonical ordinal realizations of the countable action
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


theorem width_exists (L : Leveled) (i : ℕ) : ∃ n, i < kappa (initial L) (root L) n :=
  ⟨i+1,(Nat.lt_succ_self _).trans_le ((kappa_strictMono (initial L) (root L)).id_le _)⟩

noncomputable def width (L : Leveled) (i : ℕ) := Nat.find (width_exists L i)

theorem width_spec (L : Leveled) (i : ℕ) :
    i < kappa (initial L) (root L) (width L i) := Nat.find_spec (width_exists L i)

theorem width_le (t : i < orbitAt n) : width L i ≤ n := Nat.find_min' (width_exists L i) t

noncomputable def anchorHeight (h : validAt) (i : ℕ) :=
  heightAt z h (width L i) (prefixState z (width L i) i)

theorem anchor_layer (h : validAt) (i : ℕ) :
    Layer z (width L i) (anchorHeight z h i) := by
  have e := height_layer z h (width L i) i (t:=fun k : Fin (width L i) => κ k.val)
    (fun k => .inr ⟨k.val,rfl⟩)
  rw [placed_prior] at e
  exact e

theorem anchor_le (h : validAt) (t : i < orbitAt n) :
    anchorHeight z h i ≤ heightAt z h n (prefixState z n i) := by
  have r := width_le t
  have w := height_scale z h n
  rw [w.prefix z (width_spec L i) r]
  exact (height_scale z h _).le w ((kappa_strictMono A z).monotone r) _

theorem anchor_strict (h : validAt) : StrictMono (anchorHeight z h) := by
  intro i k t
  have l := t.trans (width_spec L k)
  exact (anchor_le z h l).trans_lt ((height_scale z h _).strict
    ⟨prefix_below z _ _,(Limit.fiber _ _ _ _).mpr t⟩)

theorem anchor_action (h : validAt) (k i : ℕ) :
    anchorHeight z h ((stepAt) k i) ≤ (U) k (anchorHeight z h i) := by
  rcases le_total k (width L i) with t|t
  · have l := Limit.increasing (root L : (initial L).A) k (width_spec L i)
    rw [Limit.base,skipAt,if_neg (not_lt_of_ge t)] at l
    exact (anchor_le z h l).trans_eq (prefix_image z h t i)
  have e := (width_spec L i).trans_le ((kappa_strictMono (initial L) (root L)).monotone t)
  rw [Limit.fixed _ e]
  exact ((A).act_strictMono (D k)).le_apply


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.anchor_layer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.anchor_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.anchor_action
