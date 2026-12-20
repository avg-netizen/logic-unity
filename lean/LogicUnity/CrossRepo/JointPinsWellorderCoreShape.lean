import LogicUnity.CrossRepo.JointPinsWellorderCoreTuple

/-!
# Transport of arbitrary paired state comparisons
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


variable {i l m r : ℕ}
variable {f g : Set.Iio o → Set.Iio o}
local notation "c₀" => κ 0
local notation "c₁" => κ 1

local notation "CoreOrd" => {a : Set.Iio o // Core z a}

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}

variable {α β : Type} [Fintype α] [Fintype β]
variable {w₁ : α → Set.Iio o} {w₂ : β → Set.Iio o}
variable {v₁ : Set.Iio o → α → Set.Iio o} {v₂ : Set.Iio o → β → Set.Iio o}


theorem Value.pair_lt (u : Value z p f a) (w : Value z q g b) :
    a < b ↔ Pair z p q (fun x y => f x < g y) := by
  constructor
  · intro t
    exact pulled z u w (Pair.reverse z (pair_permits z (k:=none) t))
  intro t
  have r : Pair z a q (fun s y => s < g y) :=
    Pair.compose z (Pair.reverse z u) t (fun _ _ _ e l => e.symm.trans_lt l)
  exact Pair.lt z (Pair.compose z (Pair.reverse z w) (Pair.reverse z r)
    (fun _ _ _ e l => l.trans_eq e))

def RealTuple (p : O) (v : O → α → O) (w : α → O) :=
  ∀ i, Value z p (fun a => v a i) (w i)

theorem RealTuple.joint (u : RealTuple z p v₁ w₁) (w : RealTuple z q v₂ w₂) :
    Pair z p q (fun a b => SameOrder (Sum.elim (v₁ a) (v₂ b)) (Sum.elim w₁ w₂)) :=
  pair_union z _ _ _ _ (fun _ _ => (u _).pair_lt z (u _)) (fun _ _ => (w _).pair_lt z (w _))
    (fun _ _ => (u _).pair_lt z (w _)) (fun _ _ => (w _).pair_lt z (u _))

theorem RealTuple.under (u : RealTuple z p v₁ w₁) (d : O) (i : ℕ) :
    Seed z p (fun a => FitsUnder d (placed i (v₁ a)) ↔ FitsUnder ((j) d) (placed i w₁)) := by
  have h (k) : Pair z p p (fun a _ => v₁ a k < d ↔ w₁ k < (j) d) :=
    (seed_order z (w₁ k) d).push z (Pair.reverse z (u k))
      (W:=fun a => v₁ a k < d ↔ w₁ k < (j) d) (fun x y t e => by
        change v₁ y k = x at e
        rw [e]
        exact t.1)
      |>.self z
  exact (Terms.pair_fusion z _ h).left z (fun _ _ t => by
    rw [placed_under,placed_under]
    exact forall_congr' t)

theorem RealTuple.previous (u : RealTuple z p v₁ w₁) (w : RealTuple z q v₂ w₂)
    (L : Leveled) (d : O) (i n : ℕ) :
    Pair z p q (fun a b =>
      Previous L d (placed i (v₁ a)) (placed n (v₂ b)) ↔
      Previous L ((j) d) (placed i w₁) (placed n w₂)) :=
  ((u.joint z w).first z (u.under z d i)).mono z (fun _ _ t =>
    and_congr t.1 (compare_tuples t.2 L i n))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Value.pair_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.RealTuple.joint
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.RealTuple.previous
