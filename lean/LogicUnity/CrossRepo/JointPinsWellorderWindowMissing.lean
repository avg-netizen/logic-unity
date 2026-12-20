import LogicUnity.CrossRepo.JointPinsWellorderWindowSolution

/-!
# Every gap of a least solution leads to a missing strict separator

The start vertex need be minimal only in its own coordinate.
For any proposed seed bound some reachable strict edge has no
separator generated at that bound, even by unbounded functions.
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

variable {s : ℕ}

def Missing (R : Bounds.Problem) (x : ℕ → O) (d : O) (i l : ℕ) :=
  R.lt l i ∧ ceil (x l) = ceil (x i) ∧
    ∀ a, FromBelow z d a → x l ≤ a → x i ≤ a

theorem Missing.step (h : Missing z R x d i l) : Step z R x i l :=
  .inl ⟨h.1,h.2.1⟩

theorem Missing.independent (h : Missing z R x d i l) (m : R.Solves TailAct x) :
    ¬FromBelow z d (x l) := fun t => (m.1 _ _ h.1).not_ge (h.2.2 _ t le_rfl)

theorem Missing.down (h : Missing z R x d i l) (w : b ≤ d) : Missing z R x b i l := by
  refine ⟨h.1,h.2.1,?_⟩
  rintro a ⟨q,k,v⟩
  exact h.2.2 a ⟨q,k.trans w,v⟩

theorem missing_at (m : R.Solves TailAct x) (t : Gap z (x i) (ceil (x i)))
    (u : ∀ y, R.Solves TailAct y → x i ≤ y i) (e : x i ≤ d) :
    ∃ l s, Reach z R x i l ∧ Missing z R x d l s := by
  by_contra! h
  have r (l) := round_spec z d (x l)
  have b : Local z R x (round z d ∘ x) (Reach z R x i) := by
    refine ⟨m,fun _ e => along_gap z e m t,fun _ _ e a => e.tail a,fun l => (r l).2,?_,?_⟩
    · intro l s a w b
      apply lt_of_not_ge
      intro v
      apply h l s a
      refine ⟨w,b,fun q y k => ?_⟩
      exact ((r l).2.trans v).trans (round_le z y k)
    intro l k s _ w _
    exact round_le z ((r l).1.shift z k) ((m.2 k l s w).trans
      (((A).act_strictMono (D (k+1))).monotone (r l).2))
  have v := b.upper z .refl (d:=d) (fun l => (r l).1) u
  exact t.top.not_ge (v.trans (round_le z ⟨_,e,Generates.refl z _⟩ le_rfl))

theorem find_missing (m : R.Solves TailAct x) (t : Gap z (x i) (ceil (x i)))
    (u : ∀ y, R.Solves TailAct y → x i ≤ y i) (d : O) :
    ∃ l s, Reach z R x i l ∧ Missing z R x d l s := by
  obtain ⟨l,s,v,h⟩ := missing_at z m t u (le_max_left (x i) d)
  exact ⟨l,s,v,h.down z (le_max_right ..)⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Missing.independent
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.find_missing
