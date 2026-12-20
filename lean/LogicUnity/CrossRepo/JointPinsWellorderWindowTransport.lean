import LogicUnity.CrossRepo.JointPinsWellorderWindowCapTies

/-!
# All earlier cofinalities and comparisons are transported together

For a weak segment between strict omissions every label is
above the common cofinality of the last rounded cut. All earlier
cofinalities are unchanged, and their equality pattern is
unchanged as well.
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

noncomputable def transport : List ℕ → O → O
  | [], a => a
  | k :: w, a => derived z (k+1) (transport w a)

theorem transport_strict (w : List ℕ) : StrictMono (transport z w) := by
  induction w with
  | nil => exact strictMono_id
  | cons k w ih => exact (derived_strict z _).comp ih

theorem transport_breadth (w : List ℕ) (p : O) : breadth (transport z w p) = breadth p := by
  induction w with
  | nil => rfl
  | cons k w ih => exact (equal_breadth z (derived_exact z _ _)).trans ih

structure Travels (n : ℕ) (p q : O) (w : List ℕ) : Prop where
  levels : ∀ m ≤ n, cap z m q = transport z w (cap z m p)
  large : ∀ k ∈ w, breadth (cap z n p) < κ (k+1)
  image : cap z n q = product z w (cap z n p)

variable {w : List ℕ}

theorem Travels.breadth_eq (h : Travels z n p q w) (t : m ≤ n) :
    breadth (cap z m q) = breadth (cap z m p) :=
  (congrArg breadth (h.levels _ t)).trans (transport_breadth z _ _)

theorem Travels.same (h : Travels z n p q w) (u : m ≤ n) (v : k ≤ n) :
    cap z m q = cap z k q ↔ cap z m p = cap z k p := by
  rw [h.levels _ u,h.levels _ v]
  exact (transport_strict z _).injective.eq_iff

theorem Travels.cons (h : Travels z n p q w) (l : ¬ Origin z n q)
    (u : a ≤ (U) (k+1) q) (e : cap z n a = (U) (k+1) (cap z n q)) :
    Travels z n p a (k::w) := by
  constructor
  · intro m t
    exact (cap_derived z t l u e).trans (congrArg (derived z _) (h.levels _ t))
  · intro b t
    rcases List.mem_cons.mp t with rfl|r
    · exact (h.breadth_eq z le_rfl).symm.trans_lt
        (continuous_small z (cap_continuous z l u e))
    exact h.large _ r
  exact e.trans (congrArg ((U) (k+1)) h.image)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.transport_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Travels.breadth_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Travels.same
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Travels.cons
