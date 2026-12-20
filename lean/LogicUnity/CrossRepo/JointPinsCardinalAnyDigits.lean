import LogicUnity.CrossRepo.JointPinsCardinalLaterThreshold

/-!
# Dividing the ground order into consecutive intervals

Every positive point a gives increasing intervals of length a
indexed by the entire ground order. Their concatenation again has
the ground order type. We use the ordinary ordinal multiplication
and remainder to produce the required operation.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace AnySlot
open First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


namespace Digits

noncomputable def index (a : Ω) := Ordinal.typein (α:=Ω) (· < ·) a

theorem lt {a b : Ω} : index a < index b ↔ a < b :=
  Ordinal.typein_lt_typein _

noncomputable def zero (M : NormalMeasure Ω) :=
  wellFounded_lt.min (Set.univ : Set Ω)
    ⟨(nonempty_of_normalMeasure M).some,Set.mem_univ _⟩

theorem least (M : NormalMeasure Ω) (x : Ω) : zero M ≤ x :=
  wellFounded_lt.min_le (Set.mem_univ _)

theorem positive {x : Ω} (a : zero M < x) : 0 < index x :=
  bot_le.trans_lt (lt.mpr a)

variable (M)

include M in
theorem bound (a x y : Ω) :
    index a * index x + index y < Ordinal.type (α:=Ω) (· < ·) := by
  rw [←base_order_type (M:=M),Cardinal.lt_ord,Ordinal.card_add,Ordinal.card_mul]
  have e (b : Ω) : (index b).card < #Ω := mk_Iio_lt b (base_order_type (M:=M))
  exact add_lt_of_lt (many M).le (mul_lt_of_lt (many M).le (e _) (e _)) (e _)

noncomputable def put (a x y : Ω) := (Ordinal.typein_surj _ (bound M a x y)).choose

theorem eq (a x y : Ω) : index (put M a x y) = index a * index x + index y :=
  (Ordinal.typein_surj _ (bound M a x y)).choose_spec

theorem step {a x t y : Ω} (u : x < t) (v : y < a) (z : Ω) :
    put M a x y < put M a t z := by
  apply lt.mp
  rw [eq,eq]
  have h := add_lt_add_right (lt.mpr v) (index a * index x)
  rw [←Ordinal.mul_succ] at h
  exact h.trans_le ((mul_le_mul_right (Order.succ_le_of_lt (lt.mpr u)) _).trans
    le_self_add)

theorem within {y z : Ω} (a x : Ω) (e : y < z) :
    put M a x y < put M a x z := by
  apply lt.mp
  rw [eq,eq,add_lt_add_iff_left]
  exact lt.mpr e

theorem onto {a : Ω} (b : zero M < a) (z : Ω) :
    ∃ x y : Ω, y < a ∧ put M a x y = z := by
  have d : index z / index a ≤ index z :=
    (Ordinal.le_mul_right _ (positive b)).trans (Ordinal.mul_div_le _ _)
  have m := Ordinal.mod_lt (index z) (positive b).ne'
  obtain ⟨x,t⟩ := Ordinal.typein_surj _ (d.trans_lt (Ordinal.typein_lt_type _ z))
  obtain ⟨y,l⟩ := Ordinal.typein_surj _ (m.trans (Ordinal.typein_lt_type _ a))
  change index x = _ at t
  change index y = _ at l
  refine ⟨x,y,lt.mp (l.trans_lt m),?_⟩
  have h : index (put M a x y) = index z := by rw [eq,t,l,Ordinal.div_add_mod]
  exact le_antisymm (le_of_not_gt (fun e => h.not_gt (lt.mpr e)))
    (le_of_not_gt (fun e => h.not_lt (lt.mpr e)))

end Digits
end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Digits.bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Digits.step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Digits.within
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Digits.onto
