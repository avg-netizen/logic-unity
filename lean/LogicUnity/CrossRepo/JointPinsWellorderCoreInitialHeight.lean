import LogicUnity.CrossRepo.JointPinsWellorderCoreInitial

/-!
# Exact singleton ranks and the local critical bound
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


theorem height_small (h : validAt) (u : FitsUnder (κ n) t) (v : boundedAt t) :
    heightAt z h n t < κ n := by
  obtain ⟨w,m⟩ := place_state t
  have b : ∀ i, w i < κ n := placed_under.mp (show FitsUnder (κ n) (placed t.2 w) by
    rw [m]
    exact u)
  have e : (U) n ∘ w = w := funext (fun i =>
    (A).crit_fix _ _ ((b i).trans_eq (crit_uWord _ _ _).symm))
  have r := height_step z h n n t.2 le_rfl w
  rw [e,m,(height_scale z h n).initial (height_scale z h (n+1))
    (kappa_lt_succ A z _).le (fits_point u v)] at r
  exact (fixed_before (D n) r.symm).trans_eq (crit_uWord _ _ _)

theorem height_prior (h : validAt) (b : belowAt t (pointAt (κ n))) (e : n ≤ m) :
    heightAt z h m t < κ n := by
  obtain ⟨y,u,v,w⟩ := before_point b
  rw [(height_scale z h n).initial (height_scale z h m)
    ((kappa_strictMono A z).monotone e) b,(height_scale z h n).twin w]
  exact height_small z h u v

theorem height_point (h : validAt) (e : n ≤ m) :
    heightAt z h m (pointAt (κ n)) = κ n := by
  have s := height_scale z h m
  apply le_antisymm _ (s.point_le ((kappa_strictMono A z).monotone e))
  by_contra! t
  obtain ⟨y,b,r⟩ := s.tight t
  exact (height_prior z h b.2 e).ne r


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.height_small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.height_prior
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.height_point
