import LogicUnity.CrossRepo.JointPinsWellorderCorePad

/-!
# From well-founded strict drops at tied prices to an increasing placement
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

theorem ground_append (w : List ℕ) (k : ℕ) (a : O) :
    ground z (w ++ [k]) a = ground z w ((U) k a) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.cons_append,ground,ih,ground]

theorem gamma_move (L : Leveled) (k i : ℕ) :
    (γ) (@Limit.step (initial L) (root L) k i) = (U) k ((γ) i) := by
  change (γ) (@Limit.step (initial L) (root L) k i) = (A).act (D k) ((γ) i)
  rw [Full.moves L,Limit.read_critical]

def CriticalDrop (y : ℕ → O) (l i : ℕ) :=
  ∃ w, (γ) l < ground z w ((γ) i) ∧ y l = ground z w (y i)

theorem CriticalDrop.prepend (m : y (stepAt k i) = (U) k (y i))
    (t : CriticalDrop z y l (stepAt k i)) : CriticalDrop z y l i := by
  obtain ⟨w,b,v⟩ := t
  rw [gamma_move z L] at b
  rw [m] at v
  exact ⟨w ++ [k],b.trans_eq (ground_append z _ _ _).symm,
    v.trans (ground_append z _ _ _).symm⟩

theorem WeakCopy.tiePlacement (t : WeakCopy z L y) (m : Monotone y)
    (e : ∀ i, InHull z (y i)) (q : WellFounded (CriticalDrop z y)) :
    ∃ g, Placement z L g := by
  letI : IsWellFounded ℕ (CriticalDrop z y) := ⟨q⟩
  obtain ⟨g,b,u,v⟩ := pad_inside z e (IsWellFounded.rank (CriticalDrop z y))
  refine ⟨g,?_,b,?_⟩
  · intro i l h
    refine u _ _ (m h.le) (fun s => ?_)
    exact IsWellFounded.rank_lt_of_rel
      (show CriticalDrop z y i l from ⟨[],RealizeAbstractTables.strict A z h,s⟩)
  intro k i
  refine v k i _ (t.moves k i) (fun s => ?_)
  rw [IsWellFounded.rank_eq _ (stepAt k i)]
  exact Ordinal.iSup_le fun a => succ_le_iff.mpr
    (IsWellFounded.rank_lt_of_rel (CriticalDrop.prepend z s a.prop))

theorem WeakCopy.tieTest (t : WeakCopy z L y) (m : Monotone y)
    (e : ∀ i, InHull z (y i)) (q : WellFounded (CriticalDrop z y)) : validAt := by
  obtain ⟨_,h⟩ := t.tiePlacement z m e q
  exact h.test z


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.gamma_move
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.WeakCopy.tiePlacement
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.WeakCopy.tieTest
