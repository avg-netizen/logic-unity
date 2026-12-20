import LogicUnity.CrossRepo.JointPinsWellorderWindowBaseGap

/-!
# Nested subgraphs retaining every earlier exact equality

After restricting the labels to be high, the graphs obtained
by projecting at every earlier cutoff are nested. A single path
in the last graph works simultaneously in all earlier graphs.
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

variable {r : ℕ}

theorem high_lower (h : High z r restricted x P i l) (e : m ≤ n) (b : n ≤ r+1) :
    High z r (filtered z R (cap z m ∘ x)) x P i l := by
  obtain ⟨t,k,a,⟨u,w⟩,v⟩ := h
  exact ⟨t,k,a,⟨u,tie_coarser z w e (b.trans_lt a)⟩,v⟩

theorem drop_lower (h : Drop z r restricted x P l i) (e : m ≤ n) (b : n ≤ r+1) :
    Drop z r (filtered z R (cap z m ∘ x)) x P l i := by
  obtain ⟨s,w,t,⟨u,v⟩,c⟩ := h
  refine ⟨s,?_,t,⟨u,cap_equal z e v⟩,c⟩
  clear t u v c
  induction w with
  | refl => exact .refl
  | tail _ a ih => exact ih.tail (high_lower z a e b)

theorem path_lower (h : HighPath z r restricted x P g) (u : R.Solves TailAct x)
    (e : m ≤ n) (b : n ≤ r+1) :
    HighPath z r (filtered z R (cap z m ∘ x)) x P g :=
  ⟨solves_filter z u _,h.gap,fun l => drop_lower z (h.steps l) e b⟩

theorem over_labels (t : HighPath z r restricted x P g) (u : R.Solves TailAct x)
    (b : n ≤ r+1) (l : ℕ) (e : m ≤ n) :
    ¬ Origin z m (x (g (l+1))) :=
  drop_missing z (drop_tie z ((path_lower z t u e b).steps l)) u

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.high_lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.drop_lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.path_lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.over_labels
