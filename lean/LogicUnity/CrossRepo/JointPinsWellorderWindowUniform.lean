import LogicUnity.CrossRepo.JointPinsWellorderWindowRound

/-!
# The obstruction with the seed cutoff chosen first

For every sufficiently large cutoff all the high-label graphs
have cofinal paths in one rounded system. Even one cutoff with a
well-founded remaining strict relation therefore suffices at the
chosen coordinate.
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

variable {s : ℕ} {g : ℕ → ℕ}
local notation "rounded" => round z d ∘ x
local notation "pruned" => filtered z R (round z d ∘ x)

def HardAt (R : Bounds.Problem) (x : ℕ → O) (d : O) :=
  ∀ n, ∃ s g, HighPath z n (filtered z R (round z d ∘ x)) x (Reach z R x s) g ∧
    (∀ l, Marked z (n+1) (x (g l))) ∧
    (∀ l, round z d (x (g l)) < (j) (ceil (x (g l)))) ∧
    (∀ l, ¬FromBelow z d (x (g (l+1)))) ∧
    (∃ p ≤ d, ∀ l, Generates z p (round z d (x (g l)))) ∧
    (∀ a, ∃ i, ∀ l ≥ i, a < ceil (x (g l)))

theorem hard_at (m : R.Solves TailAct x) (t : Gap z (x i) (ceil (x i)))
    (u : ∀ v, R.Solves TailAct v → ∀ l, x l ≤ v l)
    (b : (j) (ceil (x i)) ≤ d) : HardAt z R x d := by
  intro n
  obtain ⟨s,g,_,h,v,a⟩ := least_region z m t u b n
  exact ⟨s,g,h,v,a,h.omits z m,h.single_seed z,h.escapes z⟩

def HardMinima :=
  ∃ (R : Bounds.Problem) (u : R.Feasible TailAct) (b : O), ∀ d ≥ b,
    HardAt z R (Bounds.Problem.least u) d

theorem hard_iff : HardMinima z ↔ ¬Bounds.Solvable act := by
  constructor
  · rintro ⟨R,u,b,w⟩ h
    obtain ⟨_,_,v,_⟩ := w _ le_rfl 0
    exact minimum_no_gap z h u _ (v.gap 0)
  intro h
  obtain ⟨R,u,_,_,_,v⟩ := (obstruction_iff z).mpr h
  exact ⟨R,u,_,fun _ b => hard_at z v.solves ((v.next 0).wide z v.solves).2.1
    (fun _ f => Bounds.Problem.minimum u f) b⟩

theorem no_hard (h : ¬HardMinima z) : Critical ∧ Tables :=
  no_path z (((obstruction_iff z).trans (hard_iff z).symm).not.mpr h)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.hard_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.hard_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.no_hard
