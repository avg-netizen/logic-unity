import LogicUnity.CrossRepo.JointPinsWellorderCoreScheduleDepth
import LogicUnity.CrossRepo.JointPinsWellorderWindowDerivative

/-!
# Omitting a slot deletes exactly one bound and preserves every other bound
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

theorem seed_image_iff {P : O → Prop} : Seed z ((j) a) P ↔ P a := by
  have s := seed_exact z (x:=(j) a) rfl
  constructor
  · intro u
    obtain ⟨_,r,v⟩ := (s.both z u).witness z
    exact r ▸ v
  exact fun h => s.mono z (fun _ e => e.symm ▸ h)

theorem seed_action_iff (k : ℕ) {P : O → Prop} :
    Seed z ((U) (k+1) a) P ↔ Seed z a (P ∘ (U) k) := by
  constructor
  · exact (Value.shift z a k).pull z
  exact fun h => h.push z (shift_pair z a k) (fun _ _ t e => e ▸ t)

theorem inverse_image (k : ℕ) (a : O) : inverse z k ((U) k a) = a :=
  (inverse_le z le_rfl).antisymm (((A).act_strictMono (D k)).le_iff_le.mp
    (le_inverse z _ _))

theorem fromBelow_action_iff (k : ℕ) :
    FromBelow z d ((U) (k+1) a) ↔ FromBelow z d a := by
  refine ⟨fun h => ?_,fun h => h.shift z k⟩
  have t := inverse_generated z h k
  rwa [inverse_image] at t

theorem depth_raised (n k : ℕ) :
    AtDepth z d (n+1) ((U) (k+1) a) ↔ Seed z a (fun p => AtDepth z d n ((U) k p)) :=
  seed_action_iff z k

theorem depth_hole (k : ℕ) (a d : O) : AtDepth z d k ((U) k a) := by
  induction k generalizing a with
  | zero => exact FromBelow.constant z d a
  | succ k ih =>
    exact (depth_raised z k k).mpr
      (((Value.refl z a).eq z (Value.refl z a) |>.mp rfl).mono z (fun _ _ => ih _))

theorem depth_before (t : n < k) :
    AtDepth z d n ((U) k a) ↔ AtDepth z d n a := by
  induction n generalizing k a with
  | zero =>
    cases k with
    | zero => exact (Nat.not_lt_zero _ t).elim
    | succ k => exact fromBelow_action_iff z k
  | succ n ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [depth_raised,AtDepth]
    simp only [ih (Nat.lt_of_succ_lt_succ t)]

theorem depth_after (t : k ≤ n) :
    AtDepth z d (n+1) ((U) k a) ↔ AtDepth z d n a := by
  induction k generalizing n a with
  | zero => exact seed_image_iff z
  | succ k ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [depth_raised,AtDepth]
    simp only [ih (Nat.le_of_succ_le_succ t)]


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.seed_action_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.fromBelow_action_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.depth_hole
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.depth_before
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.depth_after
