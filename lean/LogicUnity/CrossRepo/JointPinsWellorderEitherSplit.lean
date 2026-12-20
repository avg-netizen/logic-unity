import LogicUnity.CrossRepo.JointPinsWellorderCanonicalSplit

/-!
# Two particular least assignments give sufficient tests

At each countable prefix one can choose which interval family to
separate. The first consists of the original least heights, the
second of the least heights after omitting the first shift on both
sides.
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


open Bounds ShiftIteration
local notation "act" => Bounds.actions A z
universe w
variable {X : Type} [LinearOrder X] {B : EmbeddingAlgebra.{0,w} ℕ} (g : B.A)
local notation "ax" => Bounds.axes g X
local notation "E" => earlier (X:=X) g

def EitherSplit (X : Type) [LinearOrder X] :=
  ∀ (x : X) p, Optimal (Bounds.axes g X) act (earlier g x) p →
    Separated z (earlier g x) p ∨
      ∀ q, Optimal (Bounds.tail (Bounds.axes g X)) (Bounds.tail act) (earlier g x) q →
        Separated z (earlier g x) q

theorem EitherSplit.splits (h : EitherSplit z g X) : Splits z g X := by
  intro x p t
  have u : Rates (Bounds.tail ax) (Bounds.tail act) (E x) p :=
    ⟨t.1.1,fun k => t.1.2 (k+1)⟩
  rcases h x p t with v|v
  · exact ⟨p,u,v,fun a l => t.1.2 0 a l⟩
  obtain ⟨q,w⟩ := optimal_of_exists (show ∃ q, Rates (Bounds.tail ax) (Bounds.tail act)
    (E x) q from ⟨p,u⟩)
  exact ⟨q,w.1,v q w,fun a l => (w.2 p u _ (before_closed g x 0 l)).trans (t.1.2 0 a l)⟩

theorem BoundedSeeds.eitherSplit (m : ∀ x : X, Countable (Set.Iio x)) (h : BoundedSeeds z) :
    EitherSplit z g X := by
  intro x p t
  haveI := m x
  right
  intro q w
  exact h.separated z (small_before g x) ⟨_,(canonical g X).ready x 0⟩
    (fun k _ s => before_closed g x (k+1) s) w

open AppDyadicCritical
open RealizeQiUniversality (initial root)

def PrefixTest (L : Leveled) :=
  EitherSplit z (B:=initial L) (root L) FirstUncountable

theorem PrefixTest.critical (L : Leveled) (h : PrefixTest z L) : Critical := by
  have d : CanonicalTest A z L := (splits_iff z _ small_initial).mp
    (EitherSplit.splits z _ h)
  exact d.critical A z L

theorem PrefixTest.tables (L : Leveled) (h : PrefixTest z L) : Tables :=
  critical_tables.mp (h.critical z L)

theorem BoundedSeeds.prefixTest (L : Leveled) (h : BoundedSeeds z) : PrefixTest z L :=
  h.eitherSplit z _ small_initial


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.EitherSplit.splits
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.BoundedSeeds.eitherSplit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.PrefixTest.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.PrefixTest.tables
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.BoundedSeeds.prefixTest
