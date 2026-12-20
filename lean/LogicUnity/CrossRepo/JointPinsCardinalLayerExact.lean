import LogicUnity.CrossRepo.JointPinsCardinalLayerNumbers

/-!
# Exact signed threshold with one omitted point

At each level the first failure on the old points and the omitted
seed is exactly the obstruction cardinal for varying native tests.
For the original shift equation this yields a hierarchy of bounds,
with equality whenever the restricted and unrestricted tests fail
at the same first size.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Traces.Layer

local notation "D" => Set.Iio (s 1)
variable {n : ℕ} {F : Set (IterUlt M)}

theorem success (b : #F < number M n) (u : F ⊆ insert (s 1) (Set.range (kShift M))) :
    On n F := by
  have w := max_lt (large M n) b
  obtain ⟨X,v,a,t,l⟩ := expand (le_max_left _ _) (le_max_right ℵ₀ _) u
  have r := small ((tests_small (le_max_left _ _) v).trans_lt w) (tests_native X)
  exact ((board_iff a t).mpr r).mono l

variable (M)

theorem first (n : ℕ) :
    IsLeast {c | ∃ F : Set I, F ⊆ insert (s 1) (Set.range (kShift M)) ∧
      ¬ On n F ∧ #F = c} (number M n) := by
  obtain ⟨A,e,h,t⟩ := (least M n).1
  obtain ⟨X,v,_,_,l⟩ := build (large M n).le e.le h
  have f : ¬ On n (board X) := fun d => t (l n d)
  refine ⟨⟨board X,board_sub _,f,le_antisymm (board_small (large M n).le v)
    (le_of_not_gt fun b => f (success b (board_sub _)))⟩,?_⟩
  rintro _ ⟨F,u,r,rfl⟩
  exact le_of_not_gt fun b => r (success b u)

theorem signed :
    IsLeast {c | ∃ F : Set I, F ⊆ insert (s 1) (Set.range (kShift M)) ∧
      ¬ Signed F ∧ #F = c} (number M 2) := by
  simpa only [on_two] using first M 2

theorem hierarchy : gapSize M 2 ≤ threshold M ∧
    threshold M ≤ number M 2 ∧ number M 2 ≤ Order.cof D := by
  obtain ⟨F,_,n,e⟩ := (signed M).1
  exact ⟨Direct.gap_le_threshold M,(signed_exact M).2 ⟨F,e,n⟩,(bounds M 2).2⟩

variable {M}
theorem separate (h : threshold M < number M 2) :
    ∃ F : Set I, #F = threshold M ∧ ¬ Signed F ∧
      ∀ T : Set I, #T ≤ #F → T ⊆ insert (s 1) (Set.range (kShift M)) → Signed T := by
  obtain ⟨F,e,n⟩ := (signed_exact M).1
  exact ⟨F,e,n,fun T b u => on_two.mp (success ((b.trans_eq e).trans_lt h) u)⟩

theorem of_no_deep (h : ¬ Width.Residual M) : number M 2 = Order.cof D :=
  (signed M).unique (Width.single_exact h)

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.success
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.hierarchy
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.separate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.of_no_deep
