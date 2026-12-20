import LogicUnity.CrossRepo.JointPinsCardinalUnaryStretch

/-!
# The interval of parameters over each label

A parameter at a seed is the prescribed one-slot value. The least
parameter at any label is the label after stretching. Above a new
label, use offsets in the interval reserved for that label.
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

namespace Unary
open First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


variable {a b d t : IterUlt M} {k m : ℕ}

open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}

open Full.Thin (trim)
variable {B : Columns.Tails Ω}

open Classical in
noncomputable def point (B : Columns.Tails Ω) (g : Ω → Ω) (x z : I) : I :=
  if x ∈ Set.range s then line (top x) z
  else if z = s 0 then trim g x else put B (trim g x) (line (top x) z)

theorem seed_point (B : Columns.Tails Ω) (g : Ω → Ω) (i : ℕ) (z : I) :
    point B g (s i) z = line i z := by
  rw [point,if_pos (Set.mem_range_self i),(seed_band M i).top_eq]

theorem first_point (B : Columns.Tails Ω) (g : Ω → Ω) (x : I) :
    point B g x (s 0) = trim g x := by
  by_cases w : x ∈ Set.range s
  · obtain ⟨i,rfl⟩ := w
    rw [seed_point,line_seed,Full.Thin.fixes]
  rw [point,if_neg w,if_pos rfl]

theorem point_shift (B : Columns.Tails Ω) (g : Ω → Ω) (a : StrictMono p)
    (u : s 0 ≤ x) (l : Band 0 z) :
    point B g (shift M _ a x) z = shift M _ a (point B g x z) := by
  rw [point,Full.Thin.seed_iff a x,((at_top u).shift a).top_eq,point]
  split_ifs
  · exact (reindex l _ a).symm
  · rw [Full.Thin.natural]
  rw [Full.Thin.natural,←reindex l _ a,natural]

theorem within (B : Columns.Tails Ω) (g : Ω → Ω)
    (u : Band 0 z) (l : z < y) (x : I) : point B g x z < point B g x y := by
  by_cases h : x ∈ Set.range s
  · obtain ⟨i,rfl⟩ := h
    rw [seed_point,seed_point]
    exact strict _ l
  rw [point,point,if_neg h,if_neg h,if_neg (u.1.trans_lt l).ne']
  split
  · exact (le_put B _ (line (top x) z)).trans_lt (offset B _ (strict _ l))
  exact offset B _ (strict _ l)

theorem point_le (B : Columns.Tails Ω) (g : Ω → Ω)
    (x : I) (l : Band 0 z) : trim g x ≤ point B g x z := by
  rcases l.1.eq_or_lt with r|r
  · rw [←r,first_point]
  exact (first_point B g x).symm.trans_le (within B g (seed_band M 0) r x).le

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.seed_point
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.first_point
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.point_shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.within
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.point_le
