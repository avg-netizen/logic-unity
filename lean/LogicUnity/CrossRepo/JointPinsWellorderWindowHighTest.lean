import LogicUnity.CrossRepo.JointPinsWellorderWindowHighPath

/-!
# An exact high-label criterion on least assignments

From every nonimage vertex, and for each prescribed minimum
label, a reachable part of the system supports a cofinal path
using only weak labels above that minimum and infinitely many
strict comparisons.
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

variable {s a' : ℕ} {g : ℕ → ℕ}
local notation "Hard" => Relation.ReflTransGen (High z n R x P)

theorem paths (m : R.Solves TailAct x) (t : Gap z (x i) (ceil (x i)))
    (u : ∀ y, R.Solves TailAct y → ∀ l, x l ≤ y l) (n : ℕ) :
    ∃ s g, Reach z R x i s ∧ HighPath z n R x (Reach z R x s) g ∧
      (∀ l, Marked z n (x (g l))) ∧ ∀ d, ∃ a, ∀ l ≥ a, d < ceil (x (g l)) := by
  obtain ⟨w,k,s,v⟩ := next_segment z m t u n
  obtain ⟨g,h,r⟩ := high_path z m (v.wide z m).2 (fun _ b => u _ b _)
  exact ⟨_,_,v.reach z,h,r,h.escapes z⟩

def HighObstruction :=
  ∃ (R : Bounds.Problem) (u : R.Feasible TailAct), ∀ n : ℕ,
    ∃ s g, HighPath z n R (Bounds.Problem.least u)
      (Reach z R (Bounds.Problem.least u) s) g ∧
      ∀ l, Marked z n (Bounds.Problem.least u (g l))

theorem high_iff : HighObstruction z ↔ ¬Bounds.Solvable act := by
  constructor
  · rintro ⟨R,u,t⟩ b
    obtain ⟨_,_,v,_⟩ := t 0
    exact minimum_no_gap z b u _ (v.gap 0)
  intro h
  obtain ⟨R,u,_,_,_,v⟩ := (obstruction_iff z).mpr h
  have t := ((v.next 0).wide z v.solves).2.1
  refine ⟨R,u,?_⟩
  intro n
  obtain ⟨s,g,_,m,r,_⟩ := paths z v.solves t (fun _ e => Bounds.Problem.minimum u e) n
  exact ⟨s,g,m,r⟩

theorem no_high (h : ¬HighObstruction z) : Critical ∧ Tables :=
  no_path z (((obstruction_iff z).trans (high_iff z).symm).not.mpr h)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.paths
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.high_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.no_high
