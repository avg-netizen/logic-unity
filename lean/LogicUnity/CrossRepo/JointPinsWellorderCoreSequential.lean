import LogicUnity.CrossRepo.JointPinsWellorderCoreBudgetTail

/-!
# Reading the seed condition as one test per finite predecessor chain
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

def AtDepth (d : O) : ℕ → O → Prop
  | 0, a => FromBelow z d a
  | n+1, a => Seed z a (AtDepth d n)

def Before (P : X → Prop) (c : X) : ℕ → Prop
  | 0 => P c
  | n+1 => ∃ d, P d ∧ Before (fun y => d < y) c n

theorem from_path {P : X → Prop} (t : ∀ d, P d → Admits z ρ d a)
    (r : Before P c n) : AtDepth z (ρ c) n a := by
  induction n generalizing a P with
  | zero => exact (t _ r).bound z
  | succ n ih =>
    obtain ⟨d,l,u⟩ := r
    exact ((t d l).next z).mono z (fun _ h => ih h u)

theorem seed_family {ι : Type*} [Countable ι] (f : ι → O → Prop)
    (t : ∀ i, Seed z a (f i)) : Seed z a (fun b => ∀ i, f i b) :=
  (Terms.pair_fusion z (fun i b _ => f i b) (fun i => (t i).self z)).left z
    (fun _ _ h => h)

variable [Countable X]

theorem to_path {P : X → Prop} (t : ∀ c n, Before P c n → AtDepth z (ρ c) n a)
    (d : X) (h : P d) : Admits z ρ d a := by
  intro i
  induction i generalizing a P d with
  | zero => exact True.intro
  | succ i ih =>
    refine ⟨t d 0 h,?_⟩
    let Q := fun s : X × ℕ => fun b =>
      Before (fun y => d < y) s.1 s.2 → AtDepth z (ρ s.1) s.2 b
    have w (s : X × ℕ) : Seed z a (Q s) := by
      by_cases l : Before (fun y => d < y) s.1 s.2
      · have u : Seed z a (AtDepth z (ρ s.1) s.2) := t s.1 (s.2+1) ⟨d,h,l⟩
        exact u.mono z (fun _ v _ => v)
      exact ((Value.refl z a).eq z (Value.refl z a) |>.mp rfl).mono z
        (fun _ _ m => (l m).elim)
    have s := seed_family z Q w
    refine s.mono z (fun _ u c v => ?_)
    exact ih (P:=fun y => d < y) (fun x n => u (x,n)) _ v

theorem paths_iff : AdmitsAll z ρ a ↔
    ∀ c n, Before (fun _ => True) c n → AtDepth z (ρ c) n a :=
  ⟨fun t _ _ r => from_path z (fun c _ => t c) r,fun h d => to_path z h d trivial⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.from_path
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.to_path
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.paths_iff
