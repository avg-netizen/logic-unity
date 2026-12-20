import LogicUnity.CrossRepo.JointPinsWellorderWindowTranslate

/-!
# Nonimage minima persist after translation

The base can be forced above any prescribed smaller ground
point. The new upper endpoint is the length of the remaining
interval, and is again the upper endpoint of a nonimage minimum.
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

theorem Based.minimum (h : Based z R x P T) (e : P i)
    (u : ∀ y, R.Solves TailAct y → x i ≤ y i) (v : (part).Solves TailAct y) :
    (rest) i ≤ y i := by
  have b (l) (_ : P l) : (j) (low (ceil (x l))) < plus z ((shiftBase) l) (y l) :=
    (Horizon.index_strict z.val (before_after (ho:=ho) _)).trans_le (plus_left z _ _)
  have t := u _ (h.trimmed z (h.add z v) b)
  have c : StrictMono (plus z ((shiftBase) i)) := fun _ _ m => plus_strict z _ m
  apply c.le_iff_le.mp
  rw [plus_length z (h.base_lt z e).le]
  exact t.trans (trim_bound e)

theorem gap_subtract (h : Gap z p d) (t : a < d) :
    Gap z (length ((j) a) p) (length a d) := by
  have c : StrictMono (plus z ((j) a)) := fun _ _ m => plus_strict z _ m
  constructor
  · rw [←c.lt_iff_lt,plus_length z (h.bot _ t).le,←image_plus,plus_length z t.le]
    exact h.top
  intro b v
  rw [←c.lt_iff_lt,plus_length z (h.bot _ t).le,←image_plus]
  exact h.bot _ (Ordinal.lt_sub.mp v)

def GapMinimum (p d : O) :=
  Gap z p d ∧ ∃ (R : Bounds.Problem) (x : ℕ → O) (i : ℕ), R.Solves TailAct x ∧
    (∀ y, R.Solves TailAct y → x i ≤ y i) ∧ x i = p

theorem GapMinimum.translate (h : GapMinimum z p d) (u : a < d) :
    ∃ b, a < b ∧ b < d ∧ GapMinimum z (length ((j) b) p) (length b d) := by
  obtain ⟨w,R,x,i,m,t,rfl⟩ := h
  obtain ⟨T,v,l⟩ := sync z x a
  have e := upper_eq z w
  subst d
  have g : Based z R x (Reach z R x i) T :=
    ⟨region z m w v.toClosed,v,fun _ r => ⟨a,l,u.trans_le (along_upper z r)⟩⟩
  have b := start_lt z w v.small
  exact ⟨_,(le_margin l u).trans_lt (before_after (ho:=ho) _),b,
    gap_subtract z w b,_,_,i,g.subtract z,fun _ m => g.minimum z .refl t m,rfl⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Based.minimum
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.gap_subtract
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.GapMinimum.translate
