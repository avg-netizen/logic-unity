import LogicUnity.CrossRepo.JointPinsWellorderWindowBlockAction
import LogicUnity.CrossRepo.JointPinsWellorderWindowTiePath

/-!
# The exact equality subsystem must require large values

Allow any ground solution on just the ties. If it fits in the
available auxiliary blocks then it gives a solution inside the
original gap. This also permits an unrelated ordinal cutoff at
each chosen source.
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

structure Tied (R : Bounds.Problem) (x : ℕ → O) (P : ℕ → Prop) (y t : ℕ → O) : Prop where
  strict : ∀ i l, P i → R.lt l i → ceil (x l) = ceil (x i) → y l = y i → t l < t i
  weak : ∀ i k l, P i → R.move k i l → ExactCut z (ceil (x i)) (some k) (ceil (x l)) →
    y l = (U) (k+1) (y i) → t l ≤ (U) k (t i)

theorem Tied.accept (h : Tied z R x P y t) (m : Envelope z R x P y)
    (q : Sharp z x y T v) (b : ∀ i, t i < H) :
    Accept z R x P (fun i => block z n (v i) (t i)) := by
  constructor
  · intro i l e u w
    have a := m.strict _ _ e u w
    have r := q.ordinary i l
    rcases (r.1 a).eq_or_lt with c|c
    · rw [c]
      exact block_strict z _ _ (h.strict _ _ e u w (r.reflect a c))
    exact block_lt z (b l) c _
  intro i k l e u w
  have a := m.weak _ _ _ e u w
  have r := q.shifted i k l
  exact block_move z (b l) (r.1 a) (fun p => h.weak _ _ _ e u w (r.reflect a p))

theorem large_tie (m : Envelope z R x P y) (a : Region z R x P T)
    (u : ∀ v, R.Solves TailAct v → x i ≤ v i) (e : P i)
    (w : ∀ l, FromBelow z d (y l)) (c : y i < (j) (ceil (x i)))
    (h : Broad (κ (n+3)) (ceil (x i))) (p : Tied z R x P y t) :
    ∃ l, H ≤ t l := by
  by_contra! b
  obtain ⟨v,q⟩ := realize_sharp z x T w
  have f : Boundary z R x P T (fun i => block z n (v i) (t i)) := by
    refine ⟨a,p.accept z m q b,?_⟩
    intro l z'
    have k := margin_lt z (a.gap l z') a.closed.small
    exact (q.realizes.above l ((under z k).trans_le (m.le l z'))).trans_le
      (block_le z _ _ _)
  exact (block_below z h (q.realizes.below _ c) (b i)).not_ge (f.lower z e u)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Tied.accept
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.large_tie
