import LogicUnity.CrossRepo.JointPinsWellorderWindowSeparator

/-!
# The exact interval of constant endpoints

Once an upper value differs from the input, it keeps the same
value precisely up to the first critical cutoff reaching its
cofinality. Any further change before the input itself is reached
strictly increases the cofinality.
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

theorem Origin.separate (u : Origin z n p) (v : p < q) (l : L < breadth q) :
    ∃ d, Generates z q d ∧ p < d ∧ d < q := by
  obtain ⟨b,t,r⟩ := u
  exact small_separator z (a:=κ n) l t r v

theorem cap_constant (h : m ≤ n) (l : L < breadth (cap z m p)) :
    cap z n p = cap z m p := by
  apply (cap_antitone z h p).eq_or_lt.resolve_right
  intro v
  obtain ⟨d,u,t,w⟩ := (cap_spec z n p).1.separate z v l
  exact w.not_ge (cap_le z ((cap_spec z m p).1.trans z u)
    ((cap_spec z n p).2.trans t.le))

theorem cap_constant_iff (h : m ≤ n) (u : ¬ Origin z m p) :
    cap z n p = cap z m p ↔ L < breadth (cap z m p) := by
  refine ⟨fun e => ?_,cap_constant z h⟩
  rw [←e]
  apply wide_cap z
  intro b
  exact (cap_lt z u).not_ge (e.ge.trans (cap_le z b le_rfl))

theorem cap_increases (l : m ≤ n) (h : ¬Origin z n p)
    (e : cap z n p ≠ cap z m p) :
    breadth (cap z m p) ≤ L ∧ L < breadth (cap z n p) :=
  ⟨le_of_not_gt (fun t => e (cap_constant z l t)),wide_cap z h⟩

theorem breadth_cap_mono (l : m ≤ n) (h : ¬ Origin z n p) :
    breadth (cap z m p) ≤ breadth (cap z n p) := by
  by_cases e : cap z n p = cap z m p
  · exact (congrArg breadth e).ge
  have v := cap_increases z l h e
  exact v.1.trans v.2.le

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_constant_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_increases
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.breadth_cap_mono
