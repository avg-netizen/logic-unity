import LogicUnity.CrossRepo.JointPinsRankMeasure
import LogicUnity.CrossRepo.JointPinsRankCountPower

/-!
# Measured stages along the critical sequence

Iterating application produces an elementary embedding with each
successive critical point. Consequently, if the sequence had an upper
bound among the levels, its supremum would admit a universal coloring
of countable sequences.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon SubtleOmega
variable {ho : IsSuccPrelimit o} {a : (horizon ho).Arrow}
local notation "j" => Horizon.index a
local notation "κ" => firstMove a
local notation "O" => Set.Iio o
variable {b : Set.Iio o}

noncomputable def criticalSeq (a : (horizon ho).Arrow) : ℕ → O
  | 0 => firstMove a
  | n+1 => Horizon.index a (criticalSeq a n)

theorem critical_strict (a : (horizon ho).Arrow) : StrictMono (criticalSeq a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => exact first_lt a
  | succ n ih => exact Horizon.index_strict a ih

theorem Strong.measured (h : Strong a.val) (n : ℕ) :
    Nonempty (NormalMeasure (Set.Iio (criticalSeq a n))) := by
  suffices t : ∃ g : (horizon ho).Arrow, Strong g.val ∧ firstMove g = criticalSeq a n by
    obtain ⟨g,w,e⟩ := t
    rw [←e]
    exact ⟨Strong.normal (a:=g) w⟩
  induction n with
  | zero => exact ⟨a,h,rfl⟩
  | succ n ih =>
    obtain ⟨g,w,e⟩ := ih
    exact ⟨Horizon.dot a g,Strong.dot h w,(first_dot a g).trans (congrArg (j) e)⟩

structure Peak (a : (horizon ho).Arrow) (b : Set.Iio o) : Prop where
  above : ∀ n, criticalSeq a n < b
  near : ∀ x < b, ∃ n, x < criticalSeq a n

theorem peak_of_bound (k : ∀ n, criticalSeq a n ≤ b) : ∃ c, Peak a c := by
  classical
  let S := {c | ∀ n, criticalSeq a n ≤ c}
  have t : S.Nonempty := ⟨b,k⟩
  let c := wellFounded_lt.min S t
  have m : c ∈ S := wellFounded_lt.min_mem _ _
  refine ⟨c,fun n => ((critical_strict a) (Nat.lt_succ_self n)).trans_le (m _),?_⟩
  intro x l
  by_contra! u
  exact wellFounded_lt.not_lt_min S u l

theorem Peak.color (p : Peak a b) (h : Strong a.val) :
    ∃ c : (ℕ → Set.Iio b) → Set.Iio b, Coloring.Universal (Set.Iio b) c := by
  letI : Infinite (Set.Iio b) := Infinite.of_injective
    (fun n => (⟨criticalSeq a n,p.above n⟩ : Set.Iio b))
    (fun _ _ t => (critical_strict a).injective (congrArg Subtype.val t))
  exact Coloring.coloring _ (Coloring.count_power _ _ (critical_strict a) p.above p.near
    (fun n => (h.measured n).some))

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.critical_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.measured
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.peak_of_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Peak.color
