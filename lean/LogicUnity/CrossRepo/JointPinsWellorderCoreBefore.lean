import LogicUnity.CrossRepo.JointPinsWellorderCoreSequential

/-!
# The amount of predecessor space required by each test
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

theorem before_of_chain {P : X → Prop} (g : ℕ → X) (s : StrictMono g)
    (u : P (g 0)) (v : P c) (t : ∀ i < n, g i < c) : Before P c n := by
  induction n generalizing g P with
  | zero => exact v
  | succ n ih =>
    refine ⟨g 0,u,?_⟩
    exact ih (P:=fun y => g 0 < y) (fun i => g (i+1))
      (fun _ _ l => s (Nat.succ_lt_succ l)) (s (Nat.lt_succ_self _)) (t _ (Nat.zero_lt_succ _))
      (fun _ l => t _ (Nat.succ_lt_succ l))

theorem before_nat_le {P : ℕ → Prop} (u : ∀ i, P i → m ≤ i) (t : Before P k n) :
    m + n ≤ k := by
  induction n generalizing P m with
  | zero => exact u k t
  | succ n ih =>
    obtain ⟨d,r,v⟩ := t
    have b := ih (m:=d+1) (fun _ l => l) v
    have w := u _ r
    omega

theorem before_nat (i n : ℕ) : Before (fun _ => True) i n ↔ n ≤ i := by
  constructor
  · intro h
    simpa only [Nat.zero_add] using before_nat_le (fun i _ => Nat.zero_le i) h
  intro h
  exact before_of_chain id strictMono_id trivial trivial (fun _ v => v.trans_le h)

def HasInfinitePast (c : X) := ∃ g : ℕ → X, StrictMono g ∧ ∀ i, g i < c

theorem HasInfinitePast.before (t : HasInfinitePast c) (n : ℕ) :
    Before (fun _ => True) c n := by
  obtain ⟨g,s,u⟩ := t
  exact before_of_chain g s trivial trivial (fun _ _ => u _)

theorem past_omega : HasInfinitePast (toLex (Sum.inr ()) : ℕ ⊕ₗ Unit) := by
  refine ⟨fun i => toLex (.inl i),fun _ _ t => ?_,fun _ => ?_⟩
  · exact Sum.Lex.inl t
  exact Sum.Lex.sep _ _


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.before_nat
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HasInfinitePast.before
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.past_omega
