import LogicUnity.CrossRepo.JointPinsCardinalGapRows

/-!
# Simultaneous block placements with a common initial segment

The same row supplies every layout whose first gap is late enough.
When the block sizes are nondecreasing, lifting a shift that fixes
the prefix preserves the column and commutes with the placement.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

namespace Wide
open Direct Full.Thin
open JointPinsRoom.Blocks (floor col)
variable {n i j : ℕ} {ι : Type u} {c : Cardinal.{u}} {A : Set (Set Ω)}

variable {y : ℕ → IterUlt M} {r : ℕ → ℕ}


def seat (n : ℕ) (y : ℕ → I) (p : ℕ → ℕ) (i : ℕ) : I :=
  point n y (floor p i) (col p i)

structure Layout (n : ℕ) (p : ℕ → ℕ) : Prop extends JointPinsRoom.Blocks p where
  early : ∀ j < n, p (j+1) = p j + 1

theorem layout (d : StrictMono p) (z : p 0 = 0) (h : First p n) : Layout n p :=
  ⟨⟨d,z⟩,h.2⟩

theorem Layout.positions (h : Layout n p) (i : ℕ) : col p i = 0 ∨ n ≤ floor p i := by
  by_cases b : floor p i < n
  · have u := h.early _ b
    have t := h.interval i
    exact .inl (by unfold col; omega)
  exact .inr (le_of_not_gt b)

variable (v : Row M n A y) (h : Layout n p)
include v h

theorem limits (i : ℕ) : s (floor p i) ≤ seat n y p i ∧ seat n y p i < s (floor p i+1) := by
  unfold seat
  rcases h.positions i with e|e
  · rw [e,base]
    exact ⟨le_rfl,seed_strictMono M (Nat.lt_succ_self _)⟩
  refine ⟨(base n y _).symm.trans_le ((point_mono v e).monotone (Nat.zero_le _)),?_⟩
  rw [moved v e]
  have l := shift_strictMono M _ (moving n (floor p i)) (v.top (col p i))
  rw [shift_seed,show move n (floor p i) (n+1) = floor p i+1 by unfold move;split <;> omega] at l
  exact l

theorem placement : Full.Placement p (seat n y p) := by
  refine ⟨h.toBlocks,fun i j l => ?_,fun i => ?_⟩
  · have u := h.mono.lt_iff_lt.mp ((h.interval i).1.trans_lt (l.trans (h.interval j).2))
    rcases (Nat.le_of_lt_succ u).eq_or_lt with e|e
    · have z : col p i < col p j := by
        have b := h.offset_eq i
        have d := h.offset_eq j
        rw [e] at b
        omega
      have t := (h.positions j).resolve_left (by omega)
      unfold seat
      rw [e]
      exact point_mono v t z
    exact (limits v h i).2.trans_le ((seed_strictMono M).monotone
      (Nat.succ_le_of_lt e) |>.trans (limits v h j).1)
  simp only [seat,col,h.toBlocks.at_base,Nat.sub_self,base]

theorem along (w : RealizePair.Spacing p) (d : StrictMono q) (t : ∀ a < n, q a = a) (i : ℕ) :
    seat n y p (JointPinsRoom.Blocks.lift p q i) = shift M _ d (seat n y p i) := by
  obtain ⟨a,b⟩ := h.toBlocks.lift_pos w d i
  unfold seat
  rw [a,b,natural v d t _ _ (h.positions i)]

end Wide
end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.layout
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.Layout.positions
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.limits
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.placement
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.along
