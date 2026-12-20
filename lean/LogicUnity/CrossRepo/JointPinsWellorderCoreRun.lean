import LogicUnity.CrossRepo.JointPinsWellorderCoreInsertions

/-!
# Converting any descending chain to one with nested finite supports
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

structure Falling (L : Leveled) (B : ℕ → Finset X) (W : ℕ → List ℕ) (I₀ : ℕ → ℕ) : Prop where
  paths : ∀ n, Insertions (B n) (B (n+1)) (W n)
  drops : ∀ n, I₀ (n+1) < pass L (W n) (I₀ n)

theorem Falling.failure (h : Falling L B W I₀) : ¬WellFounded labelLess := by
  intro q
  apply (wellFounded_iff_isEmpty_descending_chain.mp q).false
  refine ⟨fun n => (B n,I₀ n),fun n => ?_⟩
  change labelLess (B (n+1),I₀ (n+1)) (B n,I₀ n)
  rw [Limit.common _ (Finset.Subset.refl _) (h.paths n).sub,
    Limit.included _ (Finset.Subset.refl _),(h.paths n).grow]
  exact h.drops n

theorem falling_exists (h : ¬WellFounded labelLess) :
    ∃ B : ℕ → Finset X, ∃ W I₀, Falling L B W I₀ := by
  rw [wellFounded_iff_isEmpty_descending_chain,not_isEmpty_iff] at h
  obtain ⟨x,t⟩ := h
  let B := fun n => (Finset.range (n+1)).biUnion fun i => (x i).1
  have u (n) : (x n).1 ⊆ B n := by
    intro a v
    exact Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self _),v⟩
  have r (n) : B n ⊆ B (n+1) := by
    intro a v
    obtain ⟨i,b,s⟩ := Finset.mem_biUnion.mp v
    exact Finset.mem_biUnion.mpr ⟨i,Finset.range_mono (Nat.le_succ _) b,s⟩
  choose W v using fun n => insertions_exist (r n)
  let N := fun n => (promote (B n) (x n)).2
  have e (n) : promote (B n) (x n) = (B n,N n) :=
    Prod.ext ((Limit.support _ _ _).trans (Finset.union_eq_left.mpr (u n))) rfl
  refine ⟨B,W,N,v,fun n => ?_⟩
  have b := (Limit.common _ (u (n+1)) ((u n).trans (r n))).mp (t n)
  rw [←Limit.twice _ (r n) (x n),e n,(v n).grow] at b
  exact b

theorem failure_iff_falling : ¬WellFounded labelLess ↔
    ∃ B : ℕ → Finset X, ∃ W I₀, Falling L B W I₀ :=
  ⟨falling_exists,by rintro ⟨_,_,_,h⟩; exact h.failure⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Falling.failure
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.falling_exists
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.failure_iff_falling
