import LogicUnity.CrossRepo.JointPinsWellorderWindowNestedPath

/-!
# A nested test for both all-orders assertions

One reachable region of one least solution witnesses every
high threshold, with a single path for all earlier cutoffs.
For each fixed cutoff on a path, either all projected values
are the upper image endpoints or all lie strictly inside.
The transition occurs at the same threshold on all paths.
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

variable {m : ℕ}
local notation "caps" => cap z n ∘ x
local notation "restricted" => filtered z R (cap z n ∘ x)

local notation "links" => Relation.ReflTransGen (Tie z R x P (cap z n ∘ x))
local notation "sameDrop" => EqualDrop z R x P (cap z n ∘ x)

def Simultaneous :=
  ∃ (R : Bounds.Problem) (u : R.Feasible TailAct) (i N : ℕ), ∀ n ≥ N,
    ∃ g, ∀ m ≤ n+1,
      let x := Bounds.Problem.least u
      HighPath z n (filtered z R (cap z m ∘ x)) x (Reach z R x i) g ∧
      (∀ l, ¬ Origin z m (x (g l))) ∧
      (∀ l, cap z m (x (g l)) < (j) (ceil (x (g l))) ↔ breadth (ceil (x i)) ≤ κ m) ∧
      (∀ a, ∃ s, ∀ l ≥ s, a < x (g l))

theorem simultaneous_iff : Simultaneous z ↔ ¬Bounds.Solvable act := by
  constructor
  · rintro ⟨R,u,i,N,t⟩ h
    obtain ⟨_,v⟩ := t N le_rfl
    exact minimum_no_gap z h u _ ((v 0 (Nat.zero_le _)).1.gap 0)
  intro h
  obtain ⟨R,u,f,_,_,v⟩ := (obstruction_iff z).mpr h
  have w := ((v.next 0).wide z v.solves).2.1
  obtain ⟨N,l⟩ := orbit_cofinal z (breadth (ceil (Bounds.Problem.least u (f 1))))
  refine ⟨R,u,f 1,N,?_⟩
  intro n t
  obtain ⟨g,r⟩ := nested_paths z v.solves w (fun _ m => Bounds.Problem.minimum u m _)
    (l.le.trans ((kappa_strictMono A z).monotone (t.trans (Nat.le_succ _))))
  refine ⟨g,fun m e => ⟨(r m e).1,(r m e).2.1,(r m e).2.2,?_⟩⟩
  intro a
  obtain ⟨s,b⟩ := (r m e).1.escapes z a
  exact ⟨s,fun l t => (Horizon.index_strict z.val).le_apply.trans_lt (under z (b l t))⟩

theorem no_simultaneous (h : ¬Simultaneous z) : Critical ∧ Tables :=
  no_path z (((obstruction_iff z).trans (simultaneous_iff z).symm).not.mpr h)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.simultaneous_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.no_simultaneous
