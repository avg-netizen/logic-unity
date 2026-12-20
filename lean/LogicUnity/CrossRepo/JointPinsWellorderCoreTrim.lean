import LogicUnity.CrossRepo.JointPinsWellorderCoreCriterion

/-!
# All predecessors of a singleton can be placed below its coordinate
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

local notation "boundedAt" => @Limit.Bounded (Set.Iio o) (initial L) (root L)
local notation "twinAt" => @Limit.Twin (Set.Iio o) _ (initial L) (root L)
local notation "pointAt" => @Limit.single (Set.Iio o) (initial L) (root L)
variable {F G : Finset (Set.Iio o)}


theorem bounded_less (h : boundedAt t) (w : belowAt s t) : boundedAt s := by
  let K := s.1 ∪ t.1
  apply (Limit.bounded_grow (root L : (initial L).A) K s).mp
  have u := (Limit.bounded_grow _ K t).mpr h
  have e : (Limit.grow (root L : (initial L).A) K s).1 =
      (Limit.grow (root L : (initial L).A) K t).1 := by
    erw [Limit.support,Limit.support,Finset.union_eq_left.mpr (show s.1 ⊆ K from Finset.subset_union_left),
      Finset.union_eq_left.mpr (show t.1 ⊆ K from Finset.subset_union_right)]
  unfold Limit.Bounded
  rw [e]
  exact Nat.lt_trans w u

theorem drop_tail (h : i < orbitAt (Limit.pos F d)) :
    twinAt (F,i) (F.filter (· < d),i) := by
  induction F using Finset.induction_on_max with
  | empty => simpa using (Limit.twin_self (root L : (initial L).A) ((∅ : Finset O),i))
  | insert a F t ih =>
    rcases lt_or_ge a d with l|l
    · have m : ∀ b ∈ insert a F, b < d := by
        intro b e
        rcases Finset.mem_insert.mp e with rfl|u
        · exact l
        exact (t b u).trans l
      rw [Finset.filter_true_of_mem m]
      exact Limit.twin_self _ _
    erw [Limit.pos_left (F:=F) l] at h
    have r := ih h
    have w := h.trans_le ((kappa_strictMono (initial L) (root L)).monotone
      (Limit.limit_pos F d))
    have m : a ∉ F := fun c => (t _ c).false
    have u := Limit.twin_grow (root L : (initial L).A) (insert a ∅) (F,i)
    have e : Limit.pos F a = F.card := by rw [Limit.pos,Finset.filter_true_of_mem t]
    erw [Limit.insert_any,Limit.empty,Limit.fresh _ m,e,Limit.fixed _ w] at u
    rw [Finset.filter_insert,if_neg l.not_gt]
    exact u.trans r

theorem singleton_bounded (a : O) : boundedAt (pointAt a) := by
  change orbitAt 0 < orbitAt ({a} : Finset O).card
  rw [Finset.card_singleton]
  exact kappa_lt_succ (initial L) (root L) 0

theorem before_point (h : belowAt s (pointAt d)) :
    ∃ y, FitsUnder d y ∧ boundedAt y ∧ twinAt s y := by
  have b := bounded_less (singleton_bounded _) h
  have t := drop_tail ((Limit.below_pos _ b d).mpr ((Limit.cut _ _ b).mp h))
  exact ⟨_,fun _ e => ((Finset.mem_filter (p:=(· < d))).mp e).2,t.bounded.mp b,t⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.bounded_less
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.drop_tail
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.before_point
