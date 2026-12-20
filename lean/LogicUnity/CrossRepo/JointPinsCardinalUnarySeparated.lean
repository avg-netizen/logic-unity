import LogicUnity.CrossRepo.JointPinsCardinalUnaryPoints

/-!
# Distinct labels have disjoint ordered parameter sets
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

theorem across (a : Spaced B g) (l : Fits g z) (u : s 0 ≤ x) (v : x < y) :
    point B g x z < trim g y := by
  by_cases k : x ∈ Set.range s
  · obtain ⟨i,rfl⟩ := k
    rw [seed_point]
    rcases lt_or_ge y (s (i+1)) with d|d
    · exact l.2 _ _ ⟨v.le,d⟩ v
    exact ((l.1.line i).2.trans_le d).trans_le (Full.Thin.mono (a.mono B)).le_apply
  have h := at_top u
  have d := h.1.lt_of_ne (fun e => k ⟨_,e⟩)
  rw [point,if_neg k]
  split
  · exact Full.Thin.mono (a.mono B) v
  exact (offset B _ (l.2 _ _ h d)).trans (a.offset k v)

theorem separate_points (a : Spaced B g) (l : Fits g z) (t : Band 0 d)
    (u : s 0 ≤ x) (v : x < y) : point B g x z < point B g y d :=
  (across a l u v).trans_le (point_le B g y t)

theorem lower_point (a : Spaced B g) (l : Band 0 z) (u : s 0 ≤ x) :
    s 0 ≤ point B g x z :=
  (u.trans (Full.Thin.mono (a.mono B)).le_apply).trans (point_le _ _ _ l)

theorem placed (w : Full.Placement p e) (i : ℕ) : s 0 ≤ e i := by
  have h := w.axis 0
  rw [w.blocks.zero] at h
  exact h.symm.trans_le (w.mono.monotone (Nat.zero_le i))

theorem relabel (w : Full.Placement p e) (B : Columns.Tails Ω) (g : Ω → Ω)
    (_ : StrictMono q) (k : StrictMono r) (m : ∀ i, e (q i) = shift M _ k (e i))
    (u : Band 0 z) (i : ℕ) :
    point B g (e (q i)) z = shift M _ k (point B g (e i) z) := by
  rw [m i]
  exact point_shift B g k (placed w i) u

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.across
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.separate_points
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.lower_point
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.placed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.relabel
