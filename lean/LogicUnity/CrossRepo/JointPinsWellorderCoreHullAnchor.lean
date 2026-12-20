import LogicUnity.CrossRepo.JointPinsWellorderCoreHull

/-!
# The canonical copy uses the exact finite depth of each index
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


theorem RealTuple.increasing {v : O → Fin n → O} {w : Fin n → O}
    (t : RealTuple z p v w) (m : StrictMono w) :
    Seed z p (fun a => StrictMono (v a)) := by
  refine (pair_diagonal z (t.joint z t)).mono z ?_
  intro a c i k e
  exact (c (.inl i) (.inl k)).mpr (m e)

theorem tuple_fits {t : Fin m → O} (e : StrictMono t) (w : i < orbitAt m) :
    boundedAt (placed i t) := by
  change i < orbitAt (Finset.univ.image t).card
  rw [Finset.card_image_of_injective _ e.injective,Finset.card_univ,Fintype.card_fin]
  exact w

theorem height_hull (h : validAt) (n : ℕ) {t : Fin m → O} (w : i < orbitAt m)
    (e : StrictMono t) (u : ∀ k, t k < κ n) (r : ∀ k, Early z (t k)) :
    HullLevel z n (heightAt z h n (placed i t)) := by
  induction n generalizing t with
  | zero => exact height_small z h (placed_under.mpr u) (tuple_fits e w)
  | succ n ih =>
    choose g v b using fun k => (r k).sample z
    let f := fun a k => g k a
    have l : RealTuple z (c₀) f t := v
    have y := l.scale z (height_scale z h n) (height_scale z h (n+1)) i
    apply HullLevel.into z y
    have s := (base_seed z).both z ((l.increasing z e).both z (l.under z (κ n) i))
    refine s.mono z ?_
    intro x a
    exact ih (t:=f x) a.2.1 (placed_under.mp (a.2.2.mpr (placed_under.mpr u)))
      (fun k => b k x a.1)

theorem anchor_hull (h : validAt) (i : ℕ) :
    HullLevel z (width L i) (anchorHeight z h i) := by
  have e := height_hull z h (width L i) (t:=fun k : Fin (width L i) => κ k.val)
    (width_spec L i) (fun _ _ u => kappa_strictMono A z u)
    (fun k => kappa_strictMono A z k.prop) (fun k => .inr ⟨k.val,rfl⟩)
  rw [placed_prior] at e
  exact e


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.RealTuple.increasing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.height_hull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.anchor_hull
