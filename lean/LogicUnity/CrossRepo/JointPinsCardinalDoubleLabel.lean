import LogicUnity.CrossRepo.JointPinsCardinalDoubleUpper

/-!
# Comparison records for up to two active slots

The order of a record is lexicographic in four entries. They are
the last slot, the unary upper bound there, the earlier slot, and
the original term on the initial two slots. A unary term uses
its last slot twice and is the largest at its own upper bound.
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

namespace Double
open Unary
open First
variable {H F G K : Set (IterUlt M)} {x y z : IterUlt M} {p q r : ℕ → ℕ}
variable {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))



open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}
variable {a b d t : IterUlt M} {k m : ℕ}
open Full.Thin (trim)
variable {B : Columns.Tails Ω}

@[ext] structure Label (M : NormalMeasure Ω) (α : Type v) [LinearOrder α] where
  high : α
  cap : IterUlt M
  low : α
  raw : IterUlt M
  test : Cap cap raw
  le : low ≤ high
  eq : low = high ↔ raw = up M cap

namespace Label
variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]
variable {A C : Label M α} {f : α → β} {r : β → γ}

def Before (A C : Label M α) :=
  A.high < C.high ∨ A.high = C.high ∧
    (A.cap < C.cap ∨ A.cap = C.cap ∧
      (A.low < C.low ∨ A.low = C.low ∧ A.raw < C.raw))

theorem trichotomy (A C : Label M α) : Before A C ∨ A = C ∨ Before C A := by
  rcases lt_trichotomy A.high C.high with l|u|d
  · exact .inl (.inl l)
  · rcases lt_trichotomy A.cap C.cap with l|v|d
    · exact .inl (.inr ⟨u,.inl l⟩)
    · rcases lt_trichotomy A.low C.low with l|w|d
      · exact .inl (.inr ⟨u,.inr ⟨v,.inl l⟩⟩)
      · rcases lt_trichotomy A.raw C.raw with l|m|d
        · exact .inl (.inr ⟨u,.inr ⟨v,.inr ⟨w,l⟩⟩⟩)
        · exact .inr (.inl (Label.ext u v w m))
        exact .inr (.inr (.inr ⟨u.symm,.inr ⟨v.symm,.inr ⟨w.symm,d⟩⟩⟩))
      exact .inr (.inr (.inr ⟨u.symm,.inr ⟨v.symm,.inl d⟩⟩))
    exact .inr (.inr (.inr ⟨u.symm,.inl d⟩))
  exact .inr (.inr (.inl d))

def map (A : Label M α) (m : StrictMono f) : Label M β :=
  ⟨f A.high,A.cap,f A.low,A.raw,A.test,m.monotone A.le,m.injective.eq_iff.trans A.eq⟩

theorem map_map (A : Label M α) (m : StrictMono f) (w : StrictMono r) :
    (A.map m).map w = A.map (w.comp m) := rfl

theorem Before.map (h : Before A C) (m : StrictMono f) : Before (A.map m) (C.map m) := by
  simpa only [Before,Label.map,m.lt_iff_lt,m.injective.eq_iff] using h

theorem gap (h : A.low < A.high) : Gap A.cap A.raw :=
  ⟨A.test,A.test.le.lt_of_ne (fun k => h.ne (A.eq.mpr k))⟩

theorem endpoint (h : A.cap = s 0) : A.low = A.high :=
  A.le.eq_or_lt.resolve_right (fun l => h.not_gt (gap l).high)

noncomputable def single (d : α) (h : Band 0 x) : Label M α :=
  ⟨d,x,d,up M x,⟨h,h.shift succ_strict,le_rfl,fun _ l => shift_strictMono _ _ _ l⟩,
    le_rfl,iff_of_true rfl rfl⟩

end Label
end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.Before
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.trichotomy
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.map_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.Before.map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.endpoint
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.single
