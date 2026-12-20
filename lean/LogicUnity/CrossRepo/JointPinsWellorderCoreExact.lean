import LogicUnity.CrossRepo.JointPinsWellorderCoreInitialHeight

/-!
# Canonical anchors realize all operations and orbit entries exactly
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


theorem prefix_fits (t : i < orbitAt n) : boundedAt (prefixState z n i) := by
  have h : Limit.Ordered (κ) n := fun _ _ v _ => kappa_strictMono A z v
  change i < orbitAt (Limit.prior (κ) n).card
  rw [h.card le_rfl]
  exact t

theorem anchor_near (h : validAt) (t : i < orbitAt n) :
    anchorHeight z h i = heightAt z h n (prefixState z n i) := by
  have r := width_le t
  rw [(height_scale z h n).prefix z (width_spec L i) r]
  exact ((height_scale z h _).initial (height_scale z h _)
    ((kappa_strictMono A z).monotone r)
    (fits_point (prefix_below z _ _) (prefix_fits z (width_spec L i)))).symm

theorem anchor_bound (h : validAt) (t : i < orbitAt n) : anchorHeight z h i < κ n := by
  rw [anchor_near z h t]
  exact height_small z h (prefix_below z _ _) (prefix_fits z t)

theorem anchor_eq (h : validAt) (k i : ℕ) :
    anchorHeight z h ((stepAt) k i) = (U) k (anchorHeight z h i) := by
  rcases le_total k (width L i) with t|t
  · have l := Limit.increasing (root L : (initial L).A) k (width_spec L i)
    rw [Limit.base,skipAt,if_neg (not_lt_of_ge t)] at l
    exact (anchor_near z h l).trans (prefix_image z h t i)
  have e := (width_spec L i).trans_le ((kappa_strictMono (initial L) (root L)).monotone t)
  rw [Limit.fixed _ e]
  exact ((A).crit_fix _ _ ((anchor_bound z h e).trans_eq (crit_uWord _ _ _).symm)).symm

theorem prefix_point (L : Leveled) (n : ℕ) :
    Limit.Twin (root L : (initial L).A)
      (prefixState z (n+1) (kappa (initial L) (root L) n)) (Limit.single (root L) (κ n)) := by
  have h : Limit.Ordered (κ) n := fun _ _ t _ => kappa_strictMono A z t
  have e := Limit.twin_grow (root L : (initial L).A)
    (Limit.prior ((κ) ∘ skipAt n) n) (Limit.single (root L) (κ n))
  erw [Limit.grow_single,Limit.pos_left le_rfl,h.where_inserted le_rfl,
    ←Limit.prior_early le_rfl] at e
  exact e

theorem anchor_orbit (h : validAt) (n : ℕ) : anchorHeight z h (orbitAt n) = κ n := by
  rw [anchor_near z h (kappa_lt_succ (initial L) (root L) n),
    (height_scale z h (n+1)).twin (prefix_point z L n)]
  exact height_point z h (Nat.le_succ _)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.anchor_near
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.anchor_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.anchor_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.anchor_orbit
