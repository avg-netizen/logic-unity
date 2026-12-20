import LogicUnity.CrossRepo.JointPinsWellorderWindowTie

/-!
# A local obstruction on the exact equality graph

Any generated envelope sitting below the image ceiling of a
minimal coordinate has an infinite path of exact ties with
infinitely many actual strict constraints.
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

variable {v : ℕ → Set.Iio o}

theorem TieRanks.accept (h : TieRanks z R x P y r) (m : Envelope z R x P y)
    (q : Sharp z x y T v) (u : Padded z v r g) : Accept z R x P g := by
  constructor
  · intro i l e t w
    have a := m.strict _ _ e t w
    have b := q.ordinary i l
    exact u.strict _ _ (b.1 a) (fun p => h.strict _ _ e t w (b.reflect a p))
  intro i k l e t w
  have a := m.weak _ _ _ e t w
  have b := q.shifted i k l
  exact u.weak i k l (b.1 a) (fun p => h.weak _ _ ⟨e,k,t,w,b.reflect a p⟩)

theorem TieRanks.upper (h : TieRanks z R x P y r) (m : Envelope z R x P y)
    (a : Region z R x P T) (u : ∀ v, R.Solves TailAct v → x i ≤ v i)
    (e : P i) (w : ∀ l, FromBelow z d (y l)) : (j) (ceil (x i)) ≤ y i := by
  obtain ⟨v,q⟩ := realize_sharp z x T w
  obtain ⟨g,p,t⟩ := pad_up z v r
  have f : Boundary z R x P T g := by
    refine ⟨a,h.accept z m q p,?_⟩
    intro l b
    have c := margin_lt z (a.gap l b) a.closed.small
    exact (q.realizes.above l ((under z c).trans_le (m.le l b))).trans_le (t _)
  by_contra! k
  exact (p.below _ _ (Gap_remote z (a.gap i e))
    (q.realizes.below i k)).not_ge (f.lower z e u)

theorem infinite_ties (m : Envelope z R x P y) (a : Region z R x P T)
    (u : ∀ v, R.Solves TailAct v → x i ≤ v i) (e : P i)
    (w : ∀ l, FromBelow z d (y l)) (t : y i < (j) (ceil (x i))) :
    ∃ g : ℕ → ℕ, ∀ l, EqualDrop z R x P y (g (l+1)) (g l) := by
  by_contra b
  have c : WellFounded (EqualDrop z R x P y) := by
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    exact ⟨fun q => b ⟨q.val,q.prop⟩⟩
  obtain ⟨_,k⟩ := tie_ranks z c
  exact t.not_ge (k.upper z m a u e w)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.TieRanks.accept
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.TieRanks.upper
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.infinite_ties
