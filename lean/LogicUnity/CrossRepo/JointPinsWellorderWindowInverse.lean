import LogicUnity.CrossRepo.JointPinsWellorderWindowBinaryLift

/-!
# Generated points are closed under inverse thresholds

The least argument reaching a prescribed value is the sampled
least argument. Testing against arbitrary smaller candidates
uses a common refinement of just two seeds.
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

variable {g h m r : Set.Iio o → Set.Iio o}

theorem Value.inverse (k : ℕ) (t : Value z p (back k) b) : back (k+1) p = b := by
  have s := Value.refl z p
  have v := t.comp z (Value.shift z b k)
  apply le_antisymm
  · apply inverse_le
    apply (s.le z v).mpr
    exact ((s.eq z s).mp rfl).mono z (fun _ _ => le_inverse z _ _)
  let a := back (k+1) p
  obtain ⟨_,_,_,m,u⟩ := joint z p a
  have b := u.comp z (Value.shift z a k)
  have w := (m.le z b).mp (le_inverse z _ _)
  exact ((m.comp z t).le z u).mpr (w.mono z (fun _ h => inverse_le z h))

theorem Origin.inverse (t : Origin z n p) (k : ℕ) : Origin z n (back (k+1) p) := by
  obtain ⟨b,m⟩ := Value.total z p (back k)
  rw [m.inverse z]
  exact t.trans z (m.generates z)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Value.inverse
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Origin.inverse
