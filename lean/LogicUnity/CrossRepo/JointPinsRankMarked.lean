import LogicUnity.CrossRepo.JointPinsRankNative

/-!
# What is invariant under a change of generator

Relabel the dyadic chart by indices. Every equality of programs,
comparison of their critical points, action on a named point and
both native signed languages then agree.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon AppRibbonCopy RealizeLaverLists
open LaverFBridge AppDyadicCritical RealizeQiSource RealizeAbstractTables
open LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RealizeQiTrace
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
variable {P Q : Pat} {T : Deck} {ms : List ℕ}

open SubtleOmega (Fact)
local notation "γ" => RealizeAbstractTables.gamma A
local notation "Ev" => RealizeQiSource.eval C
local notation "ShapeI" => ReflectionCompletion.ShapedFacts.Shape

theorem chart_rows (n : ℕ) (x y : ℕ → ℕ) :
    JointPins.E n (γ z ∘ x) (γ z ∘ y) ↔ JointPins.Shape n x y :=
  ⟨fun a => (JointPins.shape_map (strict A z)).mp a.shape,
    fun a => (Critical.chart (rank_joint z) (levelled z)).2 n x y a.left a.right a.le⟩

theorem chart_image (xs : List ℕ) (l : ℕ) :
    Fact (xs.map (γ z)) l ↔ ShapeI xs l := by
  have t : Critical.Marked (B:=A) z (xs.map (γ z)) := by
    intro a m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact ⟨i,rfl⟩
  have k : CompletionLos.Keeps xs (γ z) := fun _ _ _ _ => (strict A z).lt_iff_lt.symm
  exact (chart_facts z _ t l).trans (k.shape (fun _ => id) l)

structure Observations (z w : (universeAlgebra ho).A) : Prop where
  same : ∀ a b, Ev z a = Ev z b ↔ Ev w a = Ev w b
  order : ∀ a b, (A).crit (Ev z a) < (A).crit (Ev z b) ↔
    (A).crit (Ev w a) < (A).crit (Ev w b)
  act : ∀ a i k, (A).act (Ev z a) (γ z i) = γ z k ↔ (A).act (Ev w a) (γ w i) = γ w k
  image : ∀ (xs : List ℕ) l, Fact (xs.map (γ z)) l ↔ Fact (xs.map (γ w)) l
  rows : ∀ n x y, JointPins.E n (γ z ∘ x) (γ z ∘ y) ↔ JointPins.E n (γ w ∘ x) (γ w ∘ y)

theorem observations (w : (universeAlgebra ho).A) : Observations (ho:=ho) z w := by
  let l := levelled z
  have m := universeLaws ho
  refine ⟨fun a b => (RealizeQiUniversality.equality l z m a b).trans
    (RealizeQiUniversality.equality l w m a b).symm,?_,?_,
    fun xs k => (chart_image z xs k).trans (chart_image w xs k).symm,
    fun n x y => (chart_rows z n x y).trans (chart_rows w n x y).symm⟩
  · intro a b
    rw [RealizeQiUniversality.critical l z m,RealizeQiUniversality.critical l z m,
      RealizeQiUniversality.critical l w m,RealizeQiUniversality.critical l w m,
      (strict A z).lt_iff_lt,(strict A w).lt_iff_lt]
  intro a i k
  rw [RealizeQiUniversality.action l z m, RealizeQiUniversality.action l w m,
    (strict A z).injective.eq_iff,(strict A w).injective.eq_iff]

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.chart_rows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.chart_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.observations
