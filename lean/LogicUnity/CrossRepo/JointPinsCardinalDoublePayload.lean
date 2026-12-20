import LogicUnity.CrossRepo.JointPinsCardinalDoubleDigits

/-!
# A nonseed last coordinate

There are no original values prescribed inside this block.
Ordinal pairing stores the upper cut, the earlier label and
the rank of the original term, all below the next seed.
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

variable {ρ : IterUlt M → IterUlt M} {u w : IterUlt M}

namespace Label
variable {A C : Label M (IterUlt M)} {V W : Label M ℕ}

noncomputable def payload (h : Ω → Ω) (ρ : I → I) (A : Label M I) (n : ℕ) :=
  mix h n (mix h n (line n A.cap) A.low) (line n (ρ A.raw))

theorem payload_shift (a : StrictMono p) (c : Band 0 (ρ A.raw)) (n : ℕ) :
    shift M _ a (payload h ρ A n) =
      payload h ρ (A.map (shift_strictMono M _ a)) (p n) := by
  simp only [payload,map,mix_shift,reindex A.test.band,reindex c]

theorem payload_small (a : Band n A.high) (c : Band 0 (ρ A.raw)) (h : Ω → Ω) :
    payload h ρ A n < s (n+1) :=
  mix_closed _ (Nat.lt_succ_self _) (mix_closed _ (Nat.lt_succ_self _)
    (A.test.band.line _).2 (A.le.trans_lt a.2)) (c.line _).2

theorem payload_lt (a : A.high < unaryAt M n h) (b : ρ A.raw < unaryAt M 0 h)
    (l : A.cap < C.cap ∨ A.cap = C.cap ∧
      (A.low < C.low ∨ A.low = C.low ∧ A.raw < C.raw))
    (r : A.raw < C.raw → ρ A.raw < ρ C.raw) : payload h ρ A n < payload h ρ C n := by
  have y : line n (ρ A.raw) < unaryAt M n h := (strict n b).trans_eq (line_unary _ _)
  unfold payload
  rcases l with u|⟨v,w|⟨d,f⟩⟩
  · exact mix_lt (mix_lt (strict _ u) (A.le.trans_lt a) _) y _
  · rw [v]
    exact mix_lt (mix_mono _ _ _ w) y _
  rw [v,d]
  exact mix_mono _ _ _ (strict _ (r f))

end Label
end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.payload
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.payload_shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.payload_small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.payload_lt
