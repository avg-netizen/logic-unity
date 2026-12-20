import LogicUnity.CrossRepo.JointPinsWellorderWindowReach
import LogicUnity.CrossRepo.JointPinsWellorderBoundedSeeds

/-!
# A test using only active labels at exact cuts

The bound may depend on the problem. Only moves increasing
the least assignment, and only at exact gap endpoints with a
sufficiently wide source, are constrained.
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

def Sparse (R : Bounds.Problem) (x : ℕ → O) :=
  ∃ n : ℕ, ∀ i k l, Marked z n (x i) → Jump z R x i k l → k ≤ n+1

def SparseMinima :=
  ∀ (R : Bounds.Problem) (u : R.Feasible TailAct), Sparse z R (Bounds.Problem.least u)

theorem SparseMinima.solvable (h : SparseMinima z) : Bounds.Solvable act := by
  apply BoundedSeeds.solvable
  intro R u
  obtain ⟨n,b⟩ := h R u
  refine ⟨(j) (κ (n+2)),?_⟩
  intro i
  apply (generated_or_marked z n _).resolve_right
  intro v
  have s := Bounds.Problem.solves_least u
  obtain ⟨l,k,a,t,m,r⟩ := find_jump z s v (fun _ g => Bounds.Problem.minimum u g i)
  exact m.not_ge (b _ _ _ (along_marked z t s v) r)

theorem image_no_gap (a : O) : ¬ Gap z ((j) a) (ceil ((j) a)) :=
  fun h => h.top.not_ge ((Horizon.index_strict z.val).monotone (upper_le z le_rfl))

theorem minimum_no_gap (h : Bounds.Solvable act) (u : R.Feasible TailAct) (i : ℕ) :
    ¬ Gap z (Bounds.Problem.least u i) (ceil (Bounds.Problem.least u i)) := by
  obtain ⟨_,m⟩ := (exactMinima_iff A z).mpr h R u
  rw [m]
  exact image_no_gap z _

theorem sparseMinima_iff : SparseMinima z ↔ Bounds.Solvable act := by
  refine ⟨SparseMinima.solvable z,?_⟩
  intro h R u
  exact ⟨0,fun i _ _ r => (minimum_no_gap z h u i r.1).elim⟩

theorem SparseMinima.critical (h : SparseMinima z) : Critical := (h.solvable z).critical

theorem SparseMinima.tables (h : SparseMinima z) : Tables := (h.solvable z).tables


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.sparseMinima_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.SparseMinima.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.SparseMinima.tables
