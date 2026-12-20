import LogicUnity.CrossRepo.JointPinsRankStretch
import LogicUnity.CrossRepo.ImageInvarianceInitial

/-!
# Reading a cut with its terminal omega inside the ambient limit

The natural tail ensures the image facts are absolute, even for
cuts immediately above a last included point.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace WithTail

local instance wf {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] : WellFoundedLT (Plus Ω) :=
  ⟨Sum.lex_wf (wellFounded_lt (α:=Ω)) (wellFounded_lt (α:=ℕ))⟩

variable (ho : IsSuccPrelimit o) (d : Set.Iio o)

noncomputable def after : ℕ → Set.Iio o
  | 0 => d
  | n+1 => ⟨succ (after n).val,ho.succ_lt (after n).prop⟩

theorem after_strict : StrictMono (after ho d) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change (after ho d n).val < (after ho d (n+1)).val
  rw [after]
  exact lt_succ _

theorem first_after (n : ℕ) : d ≤ after ho d n :=
  (after_strict ho d).monotone (Nat.zero_le n)

noncomputable def place (x : Plus (Set.Iio d)) : Set.Iio o :=
  Sum.elim Subtype.val (after ho d) (ofLex x)

theorem place_strict : StrictMono (place ho d) := by
  intro x y m
  cases x with
  | inl x =>
    cases y with
    | inl y => exact show x < y from Sum.Lex.inl_lt_inl_iff.mp m
    | inr n => exact x.prop.trans_le (first_after ho d n)
  | inr n =>
    cases y with
    | inl y => exact (lt_asymm (Sum.Lex.inl_lt_inr y n) m).elim
    | inr m' => exact after_strict ho d (Sum.Lex.inr_lt_inr_iff.mp m)

theorem prior (x : Set.Iio o) (n : ℕ) (l : x < after ho d n) :
    x ∈ Set.range (place ho d) := by
  induction n with
  | zero => exact ⟨lo (⟨x,l⟩ : Set.Iio d),rfl⟩
  | succ n ih =>
    change x.val < (after ho d (n+1)).val at l
    rw [after] at l
    have u : x ≤ after ho d n := show x.val ≤ (after ho d n).val from le_of_lt_succ l
    rcases u.eq_or_lt with e|t
    · exact ⟨hi n,e.symm⟩
    exact ih t

theorem place_init (t : Plus (Set.Iio d)) (x : Set.Iio o) (l : x < place ho d t) :
    x ∈ Set.range (place ho d) := by
  cases t with
  | inl t => exact ⟨lo (⟨x,lt_trans l t.prop⟩ : Set.Iio d),rfl⟩
  | inr n => exact prior ho d x n l

open SubtleOmega in
theorem fact_iff (xs : List (Plus (Set.Iio d))) (k : ℕ) :
    Fact xs k ↔ Fact (xs.map (place ho d)) k :=
  ImageInvariance.fact_initial (place_strict ho d) (place_init ho d) no_end xs k

end WithTail


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.WithTail.after_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.WithTail.place_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.WithTail.place_init
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.WithTail.fact_iff
