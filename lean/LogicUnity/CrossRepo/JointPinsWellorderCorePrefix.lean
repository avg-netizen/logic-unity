import LogicUnity.CrossRepo.JointPinsWellorderCoreScaleSeed

/-!
# Deletion and extension at finite critical prefixes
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


noncomputable def prefixState (n i : ℕ) : State O := (Limit.prior (κ) n,i)

theorem placed_prior (t : ℕ → O) (n i : ℕ) :
    placed i (fun k : Fin n => t k.val) = (Limit.prior t n,i) := by
  refine Prod.ext ?_ rfl
  ext a
  change a ∈ Finset.univ.image _ ↔ a ∈ Limit.prior t n
  rw [Limit.prior_iff,Finset.mem_image]
  constructor
  · rintro ⟨k,_,rfl⟩
    exact ⟨k.val,k.prop,rfl⟩
  rintro ⟨k,r,rfl⟩
  exact ⟨⟨k,r⟩,Finset.mem_univ _,rfl⟩

theorem Scale.insert (v : Scale L d v₀) (r : k ≤ n) (i : ℕ) :
    v₀ (prefixState z (n+1) ((stepAt) k i)) =
      v₀ (Limit.prior ((κ) ∘ skipAt k) n,i) := by
  have h : Limit.Ordered (κ) n := fun _ _ t _ => kappa_strictMono A z t
  have e := v.add (Limit.prior ((κ) ∘ skipAt k) n,i) (κ k)
  rw [Limit.fresh _ (h.omitted r),h.where_inserted r,←Limit.prior_early r] at e
  exact e

theorem Scale.prefix (v : Scale L d v₀) (t : i < orbitAt k) (r : k ≤ n) :
    v₀ (prefixState z n i) = v₀ (prefixState z k i) := by
  induction n,r using Nat.le_induction with
  | base => rfl
  | succ n r ih =>
    have e := v.insert z (le_refl n) i
    have m := t.trans_le ((kappa_strictMono (initial L) (root L)).monotone r)
    rw [Limit.prior_late le_rfl,Limit.fixed _ m] at e
    exact e.trans ih

theorem prefix_below (n i : ℕ) : FitsUnder (κ n) (prefixState z n i) := by
  intro a t
  obtain ⟨k,h,rfl⟩ := Limit.prior_iff.mp t
  exact kappa_strictMono A z h

theorem prefix_image (h : validAt) (r : k ≤ n) (i : ℕ) :
    heightAt z h (n+1) (prefixState z (n+1) ((stepAt) k i)) =
      (U) k (heightAt z h n (prefixState z n i)) := by
  rw [(height_scale z h (n+1)).insert z r]
  have e := height_step z h k n i r (fun a : Fin n => κ a.val)
  have m : (U) k ∘ (fun a : Fin n => κ a.val) =
      (fun a : Fin n => ((κ) ∘ skipAt k) a.val) :=
    funext (fun _ => orbit_shift z _ _)
  rw [m,placed_prior,placed_prior] at e
  exact e


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scale.insert
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scale.prefix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.prefix_image
