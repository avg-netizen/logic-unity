import LogicUnity.CrossRepo.JointPinsWellorderCoreDepthOmit

/-!
# A bound below κ₀ detects the exact range of an omission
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

open RootCover (SmallSet)
variable {X : Type} [LinearOrder X] {F G : Finset X} {c d₀ : X}
local notation "CO" => {a : Set.Iio o // Core z a}
local notation "Bag" => SmallSet CO
variable {T : SmallSet {a : Set.Iio o // Core z a}}

variable {B : ℕ → Finset X} {W : ℕ → List ℕ} {I₀ : ℕ → ℕ}
local notation "labelLess" => @Limit.Less X _ (initial L) (root L)
local notation "promote" => @Limit.grow X _ (initial L) (root L)

variable {ρ : X → Set.Iio o}
local notation "OS" => SmallSet (Set.Iio o)
variable {T₀ : SmallSet (Set.Iio o)}

theorem fromBelow_small (t : d < c₀) : FromBelow z d a ↔ ∃ q, (j) q = a := by
  refine ⟨?_,by rintro ⟨q,rfl⟩; exact FromBelow.constant z _ _⟩
  rintro ⟨p,l,f,b⟩
  have w : Value z p f a := b
  have r : (j) p = p := (A).crit_fix z p (l.trans_lt t)
  have v := seed_exact z r.symm
  exact ⟨f p,((Value.constant z p (f p)).eq z w).mpr
    (v.mono z (fun _ e => (congrArg f e).symm))⟩

theorem seed_range (k : ℕ) :
    Seed z a (fun p => ∃ q, (U) k q = p) ↔ ∃ q, (U) (k+1) q = a := by
  constructor
  · intro t
    obtain ⟨b,v⟩ := Value.total z a (inverse z k)
    refine ⟨b,((v.comp z (Value.shift z _ k)).eq z (Value.refl z a)).mpr ?_⟩
    refine t.mono z ?_
    rintro _ ⟨q,rfl⟩
    simp only [Function.comp_apply,inverse_image,id_eq]
  rintro ⟨q,rfl⟩
  apply (seed_action_iff z k).mpr
  exact (((Value.refl z q).eq z (Value.refl z q)).mp rfl).mono z
    (fun x _ => ⟨x,rfl⟩)

theorem depth_range (t : d < c₀) (k : ℕ) :
    AtDepth z d k a ↔ ∃ q, (U) k q = a := by
  induction k generalizing a with
  | zero => exact fromBelow_small z t
  | succ k ih =>
    rw [AtDepth,←seed_range]
    exact ⟨fun m => m.mono z (fun _ e => ih.mp e),fun m => m.mono z (fun _ e => ih.mpr e)⟩

theorem action_eq_range (k : ℕ) : (U) k a = (U) (k+1) a ↔ ∃ q, (U) k q = a := by
  induction k generalizing a with
  | zero =>
    have e := (Value.constant z a a).eq z (Value.shift z a 0)
    constructor
    · intro h
      obtain ⟨x,v⟩ := ((e.mp h).both z ((Value.refl z a).eq z (Value.refl z a) |>.mp rfl)).witness z
      exact ⟨x,v.1.symm⟩
    rintro ⟨q,rfl⟩
    exact ((Value.constant z _ _).eq z (Value.shift z _ 0)).mpr
      ((seed_exact z (x:=(j) q) rfl).mono z (fun _ w => (congrArg (j) w).symm))
  | succ k ih =>
    rw [←seed_range]
    have e := (Value.shift z a k).eq z (Value.shift z a (k+1))
    exact e.trans ⟨fun m => m.mono z (fun _ h => ih.mp h),
      fun m => m.mono z (fun _ h => ih.mpr h)⟩

theorem depth_silent (t : d < c₀) (k : ℕ) :
    AtDepth z d k a ↔ (U) k a = (U) (k+1) a :=
  (depth_range z t k).trans (action_eq_range z k).symm


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.fromBelow_small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.seed_range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.depth_range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.action_eq_range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.depth_silent
