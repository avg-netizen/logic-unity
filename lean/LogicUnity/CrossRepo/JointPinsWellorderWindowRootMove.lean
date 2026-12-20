import LogicUnity.CrossRepo.JointPinsWellorderWindowFirstMinimum

/-!
# Nonimage minima pull back across exact weak moves

Prepending one variable with a single weak edge gives the
least preimage bound. At an exact cut this bound is again a
nonimage minimum, now in the source interval.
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

def newRoot (R : Bounds.Problem) (k i : ℕ) : Bounds.Problem where
  lt v w := ∃ a b, v = a+1 ∧ w = b+1 ∧ R.lt a b
  move s v w := (v = 0 ∧ s = k ∧ w = i+1) ∨
    ∃ a b, v = a+1 ∧ w = b+1 ∧ R.move s a b

theorem new_minimum (h : R.Solves TailAct x) (t : ∀ y, R.Solves TailAct y → x i ≤ y i)
    (k : ℕ) :
    ∃ y, (newRoot R k i).Solves TailAct y ∧
      (∀ v, (newRoot R k i).Solves TailAct v → y 0 ≤ v 0) ∧ y 0 = back (k+1) (x i) := by
  let y : ℕ → O := fun m => Nat.casesOn m (back (k+1) (x i)) x
  refine ⟨y,⟨?_,?_⟩,?_,rfl⟩
  · rintro _ _ ⟨_,_,rfl,rfl,u⟩
    exact h.1 _ _ u
  · rintro _ _ _ (⟨rfl,rfl,rfl⟩|⟨_,_,rfl,rfl,u⟩)
    · exact le_inverse z _ _
    exact h.2 _ _ _ u
  intro v w
  have m : R.Solves TailAct (fun l => v (l+1)) :=
    ⟨fun _ _ e => w.1 _ _ ⟨_,_,rfl,rfl,e⟩,
      fun _ _ _ e => w.2 _ _ _ (.inr ⟨_,_,rfl,rfl,e⟩)⟩
  exact inverse_le z ((t _ m).trans (w.2 k 0 _ (.inl ⟨rfl,rfl,rfl⟩)))

theorem inverse_gap (h : Gap z p b) (u : ExactCut z d (some k) b) :
    Gap z (back (k+1) p) d := by
  obtain ⟨q,t,v⟩ := exact_backward z u h.top
  refine ⟨(inverse_le z v).trans_lt t,?_⟩
  intro a r
  apply ((A).act_strictMono (D (k+1))).lt_iff_lt.mp
  exact ((shift_constant z k a).trans_lt (h.bot _ ((u.image z).1 _ r))).trans_le
    (le_inverse z _ _)

theorem GapMinimum.inverse (h : GapMinimum z p b) (u : ExactCut z d (some k) b) :
    GapMinimum z (back (k+1) p) d := by
  obtain ⟨r,R,x,i,m,v,rfl⟩ := h
  obtain ⟨y,l,t,e⟩ := new_minimum z m v k
  exact ⟨inverse_gap z r u,_,y,0,l,t,e⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.new_minimum
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.inverse_gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.GapMinimum.inverse
