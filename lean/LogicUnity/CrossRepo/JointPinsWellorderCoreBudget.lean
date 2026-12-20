import LogicUnity.CrossRepo.JointPinsWellorderCoreRunStages

/-!
# Allowing the bound on generating seeds to vary with each slot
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

def Front (ρ : X → O) : ℕ → X → O → Prop
  | 0, _, _ => True
  | n+1, x, a => FromBelow z (ρ x) a ∧
    Seed z a (fun b => ∀ d > x, Front ρ n d b)

def Admits (ρ : X → O) (x : X) (a : O) := ∀ n, Front z ρ n x a

def AdmitsAll (ρ : X → O) (a : O) := ∀ x, Admits z ρ x a

theorem Admits.bound (h : Admits z ρ c a) : FromBelow z (ρ c) a :=
  (show _ ∧ _ from h 1).1

theorem Admits.next (h : Admits z ρ c a) :
    Seed z a (fun b => ∀ d > c, Admits z ρ d b) := by
  have m (n) : Seed z a (fun b => ∀ d > c, Front z ρ n d b) :=
    (show _ ∧ _ from h (n+1)).2
  exact (seed_many z _ m).mono z (fun _ u d v n => u n d v)

theorem admits_iff : Admits z ρ c a ↔ FromBelow z (ρ c) a ∧
    Seed z a (fun b => ∀ d > c, Admits z ρ d b) := by
  refine ⟨fun h => ⟨h.bound z,h.next z⟩,?_⟩
  rintro ⟨t,u⟩ (_|n)
  · exact True.intro
  exact ⟨t,u.mono z (fun _ v d w => v d w n)⟩

theorem admits_action (k : ℕ) {P : X → Prop} (m : ∀ c, P c → ∀ d > c, P d)
    (h : ∀ c, P c → Admits z ρ c a) : ∀ c, P c → Admits z ρ c ((U) k a) := by
  induction k generalizing P a with
  | zero =>
    exact fun c v => (admits_iff z).mpr ⟨FromBelow.constant z _ _,
      (seed_exact z (x:=(j) a) rfl).mono z (fun _ e => e.symm ▸ fun d t => h d (m c v d t))⟩
  | succ k ih =>
    intro c v
    refine (admits_iff z).mpr ⟨(h c v).bound z |>.shift z k,?_⟩
    apply ((h c v).next z).push z (shift_pair z a k)
    intro b d u e
    rw [←e]
    exact ih (P:=fun i => c < i) (fun _ l _ r => l.trans r) u

theorem AdmitsAll.action (t : AdmitsAll z ρ a) (k : ℕ) : AdmitsAll z ρ ((U) k a) :=
  fun c => admits_action z k (P:=fun _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ => t _) c trivial


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Admits.next
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.admits_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.AdmitsAll.action
