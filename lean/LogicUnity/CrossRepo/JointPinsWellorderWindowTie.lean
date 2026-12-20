import LogicUnity.CrossRepo.JointPinsWellorderWindowBoundary

/-!
# Following only exact ties of a generated envelope

We weaken strict comparisons to nonstrict ones. It suffices
that their ties admit a strictly decreasing rank, which must
also be weakly decreasing on ties of the labelled inequalities.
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

variable {y g : ℕ → Set.Iio o} {r : ℕ → Ordinal.{0}}

variable {s : ℕ}

structure Envelope (R : Bounds.Problem) (x : ℕ → O) (P : ℕ → Prop) (y : ℕ → O) : Prop where
  le : ∀ i, P i → x i ≤ y i
  strict : ∀ i l, P i → R.lt l i → ceil (x l) = ceil (x i) → y l ≤ y i
  weak : ∀ i k l, P i → R.move k i l → ExactCut z (ceil (x i)) (some k) (ceil (x l)) →
    y l ≤ (U) (k+1) (y i)

def Tie (R : Bounds.Problem) (x : ℕ → O) (P : ℕ → Prop) (y : ℕ → O) (i l : ℕ) :=
  P i ∧ ∃ k, R.move k i l ∧ ExactCut z (ceil (x i)) (some k) (ceil (x l)) ∧
    y l = (U) (k+1) (y i)

def EqualDrop (R : Bounds.Problem) (x : ℕ → O) (P : ℕ → Prop) (y : ℕ → O) (l i : ℕ) :=
  ∃ s, Relation.ReflTransGen (Tie z R x P y) i s ∧ P s ∧ R.lt l s ∧
    ceil (x l) = ceil (x s) ∧ y l = y s

theorem Tie.prepend (h : Tie z R x P y i l) (v : EqualDrop z R x P y s l) :
    EqualDrop z R x P y s i := by
  obtain ⟨a,m,r⟩ := v
  exact ⟨a,m.head h,r⟩

structure TieRanks (R : Bounds.Problem) (x : ℕ → O) (P : ℕ → Prop) (y : ℕ → O)
    (r : ℕ → Ordinal.{0}) : Prop where
  strict : ∀ i l, P i → R.lt l i → ceil (x l) = ceil (x i) → y l = y i → r l < r i
  weak : ∀ i l, Tie z R x P y i l → r l ≤ r i

theorem tie_ranks (t : WellFounded (EqualDrop z R x P y)) :
    ∃ r, TieRanks z R x P y r := by
  letI : IsWellFounded ℕ (EqualDrop z R x P y) := ⟨t⟩
  refine ⟨IsWellFounded.rank (EqualDrop z R x P y),?_,?_⟩
  · intro i l b e w u
    exact IsWellFounded.rank_lt_of_rel
      (show EqualDrop z R x P y l i from ⟨i,.refl,b,e,w,u⟩)
  intro i l h
  rw [IsWellFounded.rank_eq _ l]
  exact Ordinal.iSup_le fun a => succ_le_iff.mpr
    (IsWellFounded.rank_lt_of_rel (h.prepend z a.prop))

theorem round_envelope (m : R.Solves TailAct x) (P : ℕ → Prop) (d : O) :
    Envelope z R x P (round z d ∘ x) := by
  have r (l) := round_spec z d (x l)
  refine ⟨fun _ _ => (r _).2,?_,?_⟩
  · intro i l _ e _
    exact round_le z (r i).1 ((m.1 _ _ e).le.trans (r i).2)
  intro i k l _ e _
  exact round_le z ((r i).1.shift z k) ((m.2 k i l e).trans
    (((A).act_strictMono (D (k+1))).monotone (r i).2))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tie_ranks
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.round_envelope
