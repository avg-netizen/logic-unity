import LogicUnity.CrossRepo.JointPinsWellorderWindowDistance

/-!
# Every nongenerated point has wide margins

Above any smaller generated point the interval up to a missing
point has length at least the entire seed cutoff.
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

variable {F : Set.Iio o → Set.Iio o → Set.Iio o}

local notation "len" => liftBinary z length
local notation "extAt" => liftBinary z extend

theorem len_span (a b : O) : Span (len a b) a b := by
  let f := fun i : Set.Iio (len a b) => (⟨extAt a i.val,(len_step z i.prop).1,
    (len_step z i.prop).2.1⟩ : Set.Ico a b)
  refine Span.of (OrderEmbedding.ofStrictMono f ?_)
  intro i l t
  apply lt_of_not_ge
  intro c
  have u := len_mono z a (show extAt a l.val ≤ extAt a i.val from c)
  rw [(len_step z l.prop).2.2,(len_step z i.prop).2.2] at u
  exact t.not_ge u

theorem long (t : Origin z n a) (w : ¬ Origin z n b) (u : a ≤ b) : Span L a b := by
  refine (len_span z _ _).shorter ?_
  by_contra! l
  have v := t.binary z extend (Origin.small z l)
  rw [len_inverse z u] at v
  exact w v


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.len_span
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.long
