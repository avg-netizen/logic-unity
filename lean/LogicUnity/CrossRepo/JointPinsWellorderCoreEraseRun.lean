import LogicUnity.CrossRepo.JointPinsWellorderCoreErase

/-!
# A tail of any strict ordinal run reappears at the next generator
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

variable [WellFoundedLT X]

theorem ground_next (w : List ℕ) (p : O) :
    ground z (w.map Nat.succ) p = ground (D 1) w p := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    have e := RootCover.successor (B:=A) (J:=D 1) (g:=z)
      (show (A).app z z = D 1 from Products.Abstract.jj z (le_refl 0)) k
    rw [List.map_cons,ground,ground,ih]
    dsimp only
    rw [e]

theorem erase_run (p : ∀ n, Insertions (B n) (B (n+1)) (W n))
    (t : ∀ n, y (n+1) < ground z (W n) (y n)) :
    ∃ m, ∃ B' : ℕ → Finset X, ∃ W' : ℕ → List ℕ,
      (∀ i, Insertions (B' i) (B' (i+1)) (W' i)) ∧
      (∀ i, W (m+i) = (W' i).map Nat.succ) ∧
      (∀ i, y (m+(i+1)) < ground (D 1) (W' i) (y (m+i))) := by
  let S := {c | ∃ i, c ∈ B i}
  have u := supports_nonempty z p t
  let x := wellFounded_lt.min S u
  obtain ⟨m,w⟩ : ∃ i, x ∈ B i := wellFounded_lt.min_mem S u
  have v (i) := (p (m+i)).erase (supports_mono p (Nat.le_add_right m i) w)
    (fun _ h => wellFounded_lt.min_le (s:=S) ⟨_,h⟩)
  choose W' h e using v
  refine ⟨m,fun i => (B (m+i)).erase x,W',h,e,fun i => ?_⟩
  have b := t (m+i)
  rw [e,ground_next] at b
  exact b


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.ground_next
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.erase_run
