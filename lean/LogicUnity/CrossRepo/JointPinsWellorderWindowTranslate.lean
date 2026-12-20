import LogicUnity.CrossRepo.JointPinsWellorderWindowRestricted

/-!
# The exact graph is unchanged by translating synchronized intervals

For a base chosen inside each gap, discard every edge except
the exact dependencies, then subtract the corresponding image
base from every value. The resulting assignment solves this
smaller graph, and any solution of the smaller graph can be
translated back.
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

local notation "sumAt" => liftBinary z (plus z)
local notation "len" => liftBinary z length

variable {y t : ℕ → Set.Iio o}
local notation "first" => start (ho:=ho) T
local notation "shiftBase" => fun i => (j) (start (ho:=ho) T (upper z (x i)))

local notation "part" => exactEdges z R x P
local notation "rest" => fun l => length ((j) (start (ho:=ho) T (upper z (x l)))) (x l)

structure Based (R : Bounds.Problem) (x : ℕ → O) (P : ℕ → Prop) (T : Set O) :
    Prop extends Region z R x P T where
  sync : Synced z x T
  starts : ∀ i, P i → ∃ a ∈ T, a < ceil (x i)

theorem Based.base_lt (h : Based z R x P T) (e : P i) :
    (shiftBase) i < x i := under z (start_lt z (h.gap _ e) h.closed.small)

theorem Based.fixed (h : Based z R x P T) (e : P i)
    (t : ExactCut z (ceil (x i)) (some k) (ceil (x l))) :
    (U) (k+1) ((shiftBase) i) = (shiftBase) l := by
  obtain ⟨a,r,v⟩ := h.starts _ e
  exact (shift_constant z k _).trans (congrArg (j) (h.sync.start_map z r v t))

theorem Based.add (h : Based z R x P T) (u : (part).Solves TailAct y) :
    (part).Solves TailAct (fun i => plus z ((shiftBase) i) (y i)) := by
  constructor
  · intro l i t
    have v := u.1 _ _ t
    obtain ⟨_,_,w⟩ := t
    change plus z ((j) (first (ceil (x l)))) (y l) < plus z _ _
    rw [w]
    exact plus_strict z _ v
  intro k i l t
  have v : y l ≤ (U) (k+1) (y i) := u.2 _ _ _ t
  obtain ⟨e,_,w⟩ := t
  change _ ≤ (U) (k+1) _
  rw [action_plus,h.fixed z e w]
  exact (show StrictMono (plus z _) from fun _ _ m => plus_strict z _ m).monotone v

theorem Based.subtract (h : Based z R x P T) : (part).Solves TailAct (rest) := by
  constructor
  · rintro l i ⟨e,u,w⟩
    have c : StrictMono (plus z ((shiftBase) i)) := fun _ _ m => plus_strict z _ m
    rw [←c.lt_iff_lt]
    have a : (shiftBase) i = (shiftBase) l := congrArg (fun d => (j) (first d)) w.symm
    rw [plus_length z (h.base_lt z e).le,a,
      plus_length z (h.base_lt z (h.next _ _ e (.inl ⟨u,w⟩))).le]
    exact h.solves.1 _ _ u
  rintro k i l ⟨e,u,w⟩
  have c : StrictMono (plus z ((shiftBase) l)) := fun _ _ m => plus_strict z _ m
  change _ ≤ (U) (k+1) _
  rw [←c.le_iff_le,plus_length z (h.base_lt z (h.next _ _ e (.inr ⟨k,u,w⟩))).le,
    ←h.fixed z e w,←action_plus,plus_length z (h.base_lt z e).le]
  exact h.solves.2 _ _ _ u

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Based.fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Based.add
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Based.subtract
