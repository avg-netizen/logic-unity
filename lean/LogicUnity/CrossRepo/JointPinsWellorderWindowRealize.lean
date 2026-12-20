import LogicUnity.CrossRepo.JointPinsWellorderWindowSample

/-!
# Realizing all true comparisons between generated bounds

For arbitrary lower and upper cuts on each variable the same
ground assignment preserves all the true strict comparisons and
weak inequalities of a boundedly generated list.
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


local notation "ceil" => upper z
local notation "back" => inverse z
variable {T : Set (Set.Iio o)}
local notation "low" => margin T
local notation "L" => κ (n+1)
local notation "H" => κ (n+2)
variable {f : Set.Iio o → ℕ → Set.Iio o} {i l : ℕ}
variable {P : ℕ → Prop}
local notation "topAt" => fun y => upper z (x y)
local notation "TailAct" => Bounds.tail (Bounds.actions A z)

local notation "allows" => Bounds.Problem.Permits
variable {y g : ℕ → Set.Iio o}

def Test (p q a b : O) (k : Option ℕ) (v w : O) :=
  ((j) a < p → a < v) ∧ (p < (j) b → v < b) ∧
    (allows TailAct p k q → allows act v k w)

theorem test (p q a b : O) (k : Option ℕ) : Pair z p q (Test z p q a b k) := by
  have r : Pair z p q (fun v w => allows TailAct p k q → allows act v k w) := by
    by_cases e : allows TailAct p k q
    · exact (pair_permits z e).mono z (fun _ _ l _ => l)
    exact (Terms.pair_all z _ _).mono z (fun _ _ _ h => (e h).elim)
  have s : Pair z p q (fun v w => (p < (j) b → v < b) ∧
      (allows TailAct p k q → allows act v k w)) := by
    by_cases e : p < (j) b
    · exact (r.first z (seed_below z e)).mono z (fun _ _ h => ⟨fun _ => h.1,h.2⟩)
    exact r.mono z (fun _ _ h => ⟨fun w => (e w).elim,h⟩)
  by_cases e : (j) a < p
  · exact (s.first z (seed_above z e)).mono z (fun _ _ h => ⟨fun _ => h.1,h.2⟩)
  exact s.mono z (fun _ _ h => ⟨fun w => (e w).elim,h⟩)

structure Realizes (x y : ℕ → O) (T : Set O) (g : ℕ → O) : Prop where
  above : ∀ i, (j) (margin T (upper z (x i))) < y i → margin T (upper z (x i)) < g i
  below : ∀ i, y i < (j) (upper z (x i)) → g i < upper z (x i)
  strict : ∀ i l, y l < y i → g l < g i
  weak : ∀ i k l, y l ≤ (U) (k+1) (y i) → g l ≤ (U) k (g i)

theorem realize (x : ℕ → O) (T : Set O) (t : ∀ i, FromBelow z d (y i)) :
    ∃ g, Realizes z x y T g := by
  let Q := fun i l k => Test z (y i) (y l) (margin T (upper z (x i))) (upper z (x i)) k
  obtain ⟨g,w⟩ := generated_sample z y t Q (fun _ _ _ => test z _ _ _ _ _)
  exact ⟨g,fun i => (w i i none).1,fun i => (w i i none).2.1,
    fun i l => (w i l none).2.2,fun i k l => (w i l (some k)).2.2⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.realize
