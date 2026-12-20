import LogicUnity.CrossRepo.JointPinsCardinalDoublePayload

/-!
# A single readout for all last labels

On the original seeds it agrees without any size assumptions.
The size bound is used only to separate the other blocks.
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

open Classical in
noncomputable def land (B : Columns.Tails Ω) (g h : Ω → Ω) (ρ : I → I) (A : Label M I) :=
  if A.high ∈ Set.range s then
    if A.low ∈ Set.range s then
      if l : top A.low < top A.high then pair l A.raw else line (top A.high) A.cap
    else run A.cap (top A.high) (point B g A.low (ρ A.raw))
  else if A.cap = s 0 then trim g A.high
  else put B (trim g A.high) (payload h ρ A (top A.high))

theorem seed_land (B : Columns.Tails Ω) (g h : Ω → Ω) (ρ : I → I) (V : Label M ℕ) :
    land B g h ρ (V.map (seed_strictMono M)) = V.source := by
  simp only [land,map,Set.mem_range_self,if_true,(seed_band M _).top_eq,source]

variable (B g h ρ)

theorem first_land (l : A.cap = s 0) : land B g h ρ A = trim g A.high := by
  by_cases m : A.high ∈ Set.range s
  · obtain ⟨i,d⟩ := m
    rw [land,if_pos (show A.high ∈ Set.range s from ⟨_,d⟩),A.endpoint l,←d,
      if_pos (Set.mem_range_self _),dif_neg (lt_irrefl _),(seed_band M i).top_eq,l,
      line_seed,Full.Thin.fixes]
  rw [land,if_neg m,if_pos l]

theorem anchored (k : s 0 ≤ A.low) (w : A.high = s i) :
    Anchor B g ρ i A.cap A.raw A.low (land B g h ρ A) := by
  rw [land,w,if_pos (Set.mem_range_self _),(seed_band M i).top_eq]
  by_cases a : A.low ∈ Set.range s
  · obtain ⟨j,d⟩ := a
    rw [←d,if_pos (Set.mem_range_self _),(seed_band M j).top_eq]
    have l := (seed_strictMono M).le_iff_le.mp (d.trans_le (A.le.trans_eq w))
    rcases l.eq_or_lt with rfl|b
    · rw [dif_neg (lt_irrefl _),A.eq.mp (d.symm.trans w.symm)]
      exact Anchor.endpt
    rw [dif_pos b]
    exact Anchor.old (gap (d.symm.trans_lt ((seed_strictMono M b).trans_eq w.symm))) b
  rw [if_neg a]
  have l := A.le.lt_of_ne fun e => a ⟨_,(e.trans w).symm⟩
  exact Anchor.added (gap l) k (l.trans_eq w) a

end Label
end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.land
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.seed_land
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.first_land
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.anchored
