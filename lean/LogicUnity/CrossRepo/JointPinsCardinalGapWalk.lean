import LogicUnity.CrossRepo.JointPinsCardinalGapStep

/-!
# Simultaneous finite stages

At stage i the map sends the consecutive seeds beginning at p(i)
to the consecutive seeds beginning at i. Each tested point below
the next source seed is consequently at its final value.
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

variable {G : Choices M} {i : ℕ}
variable (v : Valid F G) (h : Allowed M (#F) p)
include v h

theorem walk_diagram (i : ℕ) : DiagramOn F (walk G p i) := by
  induction i with
  | zero => exact ⟨fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  | succ i ih => exact ih.comp (v _ _ _ (h.step i)).2 (Set.mapsTo_image _ _)

theorem walk_shift (i : ℕ) (x : I) :
    walk G p i (shift M _ h.1 x) = shift M _ (residual_mono h.1 i) x := by
  induction i with
  | zero =>
    exact (RealizePair.slot_agree h.1 (residual_mono h.1 0) x).mpr
      (fun j _ => congrFun (initial h.2.1).symm j)
  | succ i ih =>
    let g := stretch_mono i (width p i)
    let r := residual_mono h.1 (i+1)
    have e : shift M _ (residual_mono h.1 i) x = shift M _ g (shift M _ r x) := by
      rw [←shift_comp]
      exact (RealizePair.slot_agree _ _ x).mpr fun j _ => congrFun (factor h.1 i) j
    rw [walk,Function.comp_apply,ih,e]
    exact (v _ _ _ (h.step i)).1 _

theorem walk_seeds (i t : ℕ) : walk G p i (s (p i+t)) = s (i+t) := by
  induction i generalizing t with
  | zero => simp [walk,h.2.1]
  | succ i ih =>
    have a : p i < p (i+1) := h.1 (Nat.lt_succ_self i)
    have b : p (i+1) + t = p i + (1+t+width p i) := by unfold width;omega
    have e : s (i+(1+t+width p i)) =
        shift M _ (stretch_mono i (width p i)) (s (i+1+t)) := by
      rw [shift_seed]
      congr 1
      unfold stretch
      split_ifs <;> omega
    rw [walk,Function.comp_apply,b,ih,e]
    exact (v _ _ _ (h.step i)).1 _

theorem walk_fixed {x : I} (a : s (p i+1) ∈ F) (m : x ∈ F) (l : x < s (p i+1))
    (j : ℕ) (k : i ≤ j) : walk G p j x = walk G p i x := by
  have d := ((walk_diagram v h i).order m a).mp l
  rw [walk_seeds v h i 1] at d
  induction k with
  | refl => rfl
  | @step j t ih =>
    have e : shift M _ (stretch_mono j (width p j)) (walk G p i x) = walk G p i x :=
      shift_fix_lt_seed _ _ _ (i+1) (fun _ r => if_pos ((Nat.le_of_lt_succ r).trans t)) d
    rw [walk,Function.comp_apply,ih]
    exact (congrArg (G (walk G p j) j (width p j)) e.symm).trans ((v _ _ _ (h.step j)).1 _)

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.walk_diagram
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.walk_shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.walk_seeds
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.walk_fixed
