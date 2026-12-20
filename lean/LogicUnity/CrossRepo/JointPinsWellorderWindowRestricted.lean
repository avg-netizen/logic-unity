import LogicUnity.CrossRepo.JointPinsWellorderWindowStarts

/-!
# Restricting to the exact dependencies

If a shifted solution of the smaller graph clears the synchronized
lower bounds, clipping it gives a solution on the original graph.
A minimum at any chosen interior coordinate therefore persists.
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

open scoped Classical

def exactEdges (R : Bounds.Problem) (x : ℕ → O) (P : ℕ → Prop) : Bounds.Problem where
  lt l i := P i ∧ R.lt l i ∧ ceil (x l) = ceil (x i)
  move k i l := P i ∧ R.move k i l ∧ ExactCut z (ceil (x i)) (some k) (ceil (x l))

local notation "part" => exactEdges z R x P

noncomputable def trim (x y : ℕ → O) (P : ℕ → Prop) (i : ℕ) :=
  if P i then min (x i) (y i) else x i

theorem trim_le (x y : ℕ → O) (P : ℕ → Prop) (i : ℕ) : trim x y P i ≤ x i := by
  unfold trim
  split
  · exact min_le_left _ _
  exact le_rfl

theorem trim_bound (e : P i) : trim x y P i ≤ y i := by
  rw [trim,if_pos e]
  exact min_le_right _ _

theorem Region.trimmed (h : Region z R x P T) (m : (part).Solves TailAct y)
    (b : ∀ i, P i → (j) (low (ceil (x i))) < y i) :
    R.Solves TailAct (trim x y P) := by
  constructor
  · intro l i t
    have u := h.solves.1 _ _ t
    have v := (trim_le x y P l).trans_lt u
    by_cases e : P i
    · rw [show trim x y P i = min (x i) (y i) from if_pos e]
      refine lt_min v ?_
      rcases (upper_mono z u.le).eq_or_lt with w|w
      · exact (trim_bound (h.next _ _ e (.inl ⟨t,w⟩))).trans_lt (m.1 _ _ ⟨e,t,w⟩)
      have a := (Horizon.index_strict z.val).monotone (le_margin (h.closed.contains l) w)
      exact ((trim_le x y P l).trans (le_upper z _)).trans_lt (a.trans_lt (b _ e))
    exact v.trans_eq (show trim x y P i = x i from if_neg e).symm
  intro k i l t
  have u : x l ≤ (U) (k+1) (x i) := h.solves.2 _ _ _ t
  have v := (trim_le x y P l).trans u
  change trim x y P l ≤ (U) (k+1) (trim x y P i)
  by_cases e : P i
  · have w : (U) (k+1) (trim x y P i) = min ((U) (k+1) (x i)) ((U) (k+1) (y i)) := by
      rw [show trim x y P i = min (x i) (y i) from if_pos e]
      exact ((A).act_strictMono (D (k+1))).monotone.map_min
    rw [w]
    refine le_min v ?_
    rcases lands z (h.gap i e) u with r|⟨_,r⟩
    · have a := (Horizon.index_strict z.val).monotone (h.closed.reach z r)
      rw [←shift_constant] at a
      exact ((trim_le x y P l).trans (le_upper z _)).trans (a.trans
        (((A).act_strictMono (D (k+1))).monotone (b _ e).le))
    exact (trim_bound (h.next _ _ e (.inr ⟨k,t,r⟩))).trans (m.2 _ _ _ ⟨e,t,r⟩)
  rw [show trim x y P i = x i from if_neg e]
  exact v

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Region.trimmed
