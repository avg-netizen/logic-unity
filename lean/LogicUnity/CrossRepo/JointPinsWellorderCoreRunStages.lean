import LogicUnity.CrossRepo.JointPinsWellorderCoreEraseRun

/-!
# Every fixed later generator also misses the closed intervals on a tail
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

variable [WellFoundedLT X] [Countable X]

theorem later_misses (p : ∀ n, Insertions (B n) (B (n+1)) (W n))
    (t : ∀ n, y (n+1) < ground z (W n) (y n)) (k : ℕ) :
    ∃ n, ∀ i ≥ n, MissesCore (D k) (y (i+1)) (ground z (W i) (y i)) := by
  induction k generalizing z B W y with
  | zero => exact run_misses z p t
  | succ k ih =>
    obtain ⟨m,B',W',u,v,s⟩ := erase_run z p t
    obtain ⟨n,r⟩ := ih (uWord A z 1) (B:=B') (W:=W') (y:=fun i => y (m+i)) u s
    refine ⟨m+n,fun i l => ?_⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right m n).trans l)
    have e := RootCover.successor (B:=A) (J:=uWord A z 1) (g:=z)
      (show (A).app z z = uWord A z 1 from Products.Abstract.jj z (le_refl 0)) k
    rw [v,ground_next,←e]
    exact r d (Nat.le_of_add_le_add_left l)

omit [WellFoundedLT X] [Countable X] in
theorem Falling.strict_gamma (t : Falling L B W I₀) (n : ℕ) :
    (γ) (I₀ (n+1)) < ground z (W n) ((γ) (I₀ n)) := by
  rw [←gamma_pass z L]
  exact RealizeAbstractTables.strict A z (t.drops n)

theorem Falling.eventual_gap (t : Falling L B W I₀) (k : ℕ) :
    ∃ n, ∀ i ≥ n, MissesCore (D k) ((γ) (I₀ (i+1)))
      (ground z (W i) ((γ) (I₀ i))) :=
  later_misses z t.paths (y:=(γ) ∘ I₀) (t.strict_gamma z) k


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.later_misses
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Falling.strict_gamma
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Falling.eventual_gap
