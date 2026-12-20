import LogicUnity.CrossRepo.JointPinsWellorderWindowTied

/-!
# Removing all nonties before discarding the low labels

The retained graph has the original strict edges only when the
two endpoints tie. A labelled edge remains only when its image
comparison is exact. Every sufficiently broad minimum forces a
cofinal high-label path in this smaller graph.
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

variable {v t : ℕ → Set.Iio o}

def filtered (R : Bounds.Problem) (y : ℕ → O) : Bounds.Problem where
  lt l i := R.lt l i ∧ y l = y i
  move k i l := R.move k i l ∧ y l = (U) (k+1) (y i)

local notation "sub" => filtered z R y

theorem solves_filter (m : R.Solves TailAct x) (y : ℕ → O) :
    (filtered z R y).Solves TailAct x :=
  ⟨fun _ _ e => m.1 _ _ e.1,fun _ _ _ e => m.2 _ _ _ e.1⟩

theorem tied_of_filtered (m : Accept z sub x P t) : Tied z R x P y t :=
  ⟨fun _ _ e u w v => m.strict _ _ e ⟨u,v⟩ w,
    fun _ _ _ e u w v => m.weak _ _ _ e ⟨u,v⟩ w⟩

theorem high_filtered (m : Envelope z R x P y) (a : Region z R x P T)
    (u : ∀ v, R.Solves TailAct v → x i ≤ v i) (e : P i)
    (w : ∀ l, FromBelow z d (y l)) (c : y i < (j) (ceil (x i)))
    (h : Broad (κ (n+3)) (ceil (x i))) :
    ∃ g, HighPath z n sub x P g := by
  have v : ¬ WellFounded (Drop z n sub x P) := by
    intro r
    obtain ⟨t,q,b⟩ := high_accepted z r
    obtain ⟨l,f⟩ := large_tie z m a u e w c h (tied_of_filtered z q)
    exact f.not_gt (b l).2
  by_contra r
  apply v
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨g,t⟩
  exact r ⟨g,solves_filter z a.solves y,fun l => a.gap _ ((t l).start z),t⟩

theorem drop_tie (h : Drop z n sub x P l i) : EqualDrop z R x P y l i := by
  obtain ⟨s,b,e,⟨u,v⟩,w⟩ := h
  refine ⟨s,?_,e,u,w,v⟩
  clear e u w v
  induction b with
  | refl => exact .refl
  | tail _ t ih =>
    obtain ⟨a,k,_,⟨p,q⟩,r⟩ := t
    exact ih.tail ⟨a,k,p,r,q⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.high_filtered
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.drop_tie
