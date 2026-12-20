import LogicUnity.CrossRepo.JointPinsWellorderWindowSequence

/-!
# An exact obstruction on one path of dependencies

An obstruction must occur from every nonimage coordinate of
every least shifted solution. Thus it suffices to exclude a
single infinite path of the specified form in each such system.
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

variable {r w c : ℕ → ℕ}

def Obstruction :=
  ∃ (R : Bounds.Problem) (u : R.Feasible TailAct) (r w c : ℕ → ℕ),
    Sequence z R (Bounds.Problem.least u) r w c

theorem image_iff (p : O) : (∃ a, (j) a = p) ↔ ¬Gap z p (ceil p) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact image_no_gap z a
  intro h
  exact ⟨_,(le_upper z p).eq_or_lt.resolve_right (fun l => h (upper_gap z l)) |>.symm⟩

theorem at_coordinate (u : R.Feasible TailAct) (i n : ℕ) :
    (∃ a, (j) a = Bounds.Problem.least u i) ∨
      ∃ r w c, r 0 = i ∧ c 0 = n ∧ Sequence z R (Bounds.Problem.least u) r w c := by
  by_cases h : Gap z (Bounds.Problem.least u i) (ceil (Bounds.Problem.least u i))
  · exact .inr (run z (Bounds.Problem.solves_least u) h
      (fun _ t => Bounds.Problem.minimum u t) _)
  exact .inl ((image_iff z _).mpr h)

theorem obstruction_iff : Obstruction z ↔ ¬ Bounds.Solvable act := by
  constructor
  · rintro ⟨R,u,r,w,c,t⟩ h
    exact minimum_no_gap z h u _ (((t.next 0).wide z t.solves).2.1)
  intro k
  by_contra m
  apply k
  apply BoundedSeeds.solvable
  intro R u
  refine ⟨κ 0,?_⟩
  intro i
  rcases at_coordinate z u i 0 with ⟨a,e⟩|⟨r,w,c,_,_,t⟩
  · rw [←e]
    exact FromBelow.constant z _ _
  exact (m ⟨R,u,r,w,c,t⟩).elim

theorem no_path (h : ¬ Obstruction z) : Critical ∧ Tables := by
  have u := not_not.mp ((obstruction_iff z).not.mp h)
  exact ⟨u.critical,u.tables⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.image_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.at_coordinate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.obstruction_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.no_path
