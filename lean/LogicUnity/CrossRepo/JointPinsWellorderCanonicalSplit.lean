import LogicUnity.CrossRepo.JointPinsWellorderSeparated

/-!
# Exact comparison by separating a single family of ordinal lists

The list is indexed by the canonical names in one prefix. One
assignment respecting all old bounds and meeting the strict
intervals by bounded generators suffices.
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

theorem rates_push {β : Type} [LinearOrder β] {u : ℕ → β → β} {p : β → O} {S : Set β}
    (m : Rates u act S p) : Rates u (Bounds.tail act) S ((j) ∘ p) := by
  refine ⟨fun _ v _ r t => (Horizon.index_strict z.val) (m.1 v r t),?_⟩
  intro k a v
  change (A).act z (p (u k a)) ≤ (A).act ((A).app z (D k)) ((A).act z (p a))
  rw [(A).act_app]
  exact ((A).act_strictMono z).monotone (m.2 _ a v)

def Splits (X : Type) [LinearOrder X] :=
  ∀ (x : X) p, Optimal (Bounds.axes g X) act (earlier g x) p →
    ∃ q, Rates (Bounds.tail (Bounds.axes g X)) (Bounds.tail act) (earlier g x) q ∧
      Separated z (earlier g x) q ∧ ∀ a ∈ earlier g x, q (Bounds.axes g X 0 a) ≤ (j) (p a)

theorem splits_iff (m : ∀ x : X, Countable (Set.Iio x)) :
    Splits z g X ↔ Diagonal g act X := by
  constructor
  · intro h x p v a s
    obtain ⟨q,w⟩ := optimal_of_exists (show ∃ q, Rates ax act (E x) q from ⟨p,v⟩)
    obtain ⟨y,r,t,b⟩ := h x q w
    haveI := m x
    exact t.cut z (small_before g x) (fun k _ u => before_closed g x (k+1) u)
      r (before_closed g x 0 s) ((b a s).trans ((Horizon.index_strict z.val).monotone
        (w.2 p v a s)))
  intro h x p v
  obtain ⟨q,w,b⟩ := (commutes_iff _).mpr h x p v
  refine ⟨_,rates_push z w.1,Separated.push z w.1.1,?_⟩
  exact fun a l => (congrArg (j) (b a l)).le


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.rates_push
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.splits_iff
