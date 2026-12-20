import LogicUnity.CrossRepo.JointPinsCardinalCuts

/-!
# The unrestricted order threshold for the original shift pair

The inverse on the range extends to a map increasing from each
prescribed point to every larger point. At each step the new value
may be kept below the original argument even after applying the shift.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "j" => up M
local notation "k" => kShift M
local notation "D" => Set.Iio (s 1)

variable {F : Set (IterUlt M)}

/-- Every test of size below the first gap's cofinality admits a
retraction. The output at a tested point is strictly below the
output at *every* larger argument, tested or otherwise. -/
theorem order_retraction (small : #F < Order.cof D) :
    ∃ g, Function.LeftInverse g k ∧ (∀ x, k (g x) ≤ x) ∧
      ∀ x ∈ F, ∀ y, x < y → g x < g y := by
  classical
  let V (x : I) := {z : I // k z ≤ x}
  have step (x : I) (prev : ∀ y, y < x → V y) :
      ∃ z : V x, (∀ p, k p = x → z.val = p) ∧
        ∀ y ∈ F, ∀ l : y < x, (prev y l).val < z.val := by
    by_cases m : x ∈ Set.range k
    · obtain ⟨p,rfl⟩ := m
      have t := (skip_mover M).mono
      exact ⟨⟨p,le_rfl⟩, fun q e => t.injective e.symm,
        fun y _ l => t.lt_iff_lt.mp ((prev y l).property.trans_lt l)⟩
    let A := F ∩ Set.Iio x
    have sA : #A < Order.cof D := (mk_le_mk_of_subset Set.inter_subset_left).trans_lt small
    obtain ⟨q,l,b⟩ := bound_family sA x (fun y : A => (prev y.val y.property.2).val)
      fun y => (prev y.val y.property.2).property.trans_lt y.property.2
    exact ⟨⟨q,l⟩,fun p e => (m ⟨p,e⟩).elim, fun y hy ly => b ⟨y,hy,ly⟩⟩
  choose f hf using step
  let G : ∀ x, V x := wellFounded_lt.fix f
  have eq (x : I) : G x = f x (fun y _ => G y) := wellFounded_lt.fix_eq _ _
  refine ⟨fun x => (G x).val,?_,fun x => (G x).property,?_⟩
  · intro z
    change (G (k z)).val = z
    rw [eq (k z)]
    exact (hf _ _).1 z rfl
  intro x h y l
  change (G x).val < (G y).val
  rw [eq y]
  exact (hf y (fun t _ => G t)).2 x h l

theorem order_application (small : #F < Order.cof D) :
    ∃ r : I → I, (∀ z, r (k z) = k (j z)) ∧
      (∀ x ∈ F, ∀ y, x < y → r x < r y) ∧
      (∀ y, ∀ z, y < k z → r y < r (k z)) := by
  obtain ⟨g,inv,u,v⟩ := order_retraction small
  have t := (skip_mover M).mono
  refine ⟨k ∘ j ∘ g,?_,fun _ h _ l => t (up_strict (v _ h _ l)),?_⟩
  · intro z
    simp only [Function.comp_apply,inv z]
  intro y z l
  simp only [Function.comp_apply,inv z]
  exact t (up_strict (t.lt_iff_lt.mp ((u y).trans_lt l)))

theorem gap_lt (small : #F < Order.cof D) : GapTest F := by
  obtain ⟨r,e,u,_⟩ := order_application small
  exact ⟨r,fun x a y _ l => u x a y l,fun z _ => e z⟩

variable (M)

theorem unrestricted_order_threshold :
    IsLeast {c | ∃ F : Set I, ¬ GapTest F ∧ #F = c} (Order.cof D) := by
  obtain ⟨F,_,n,h⟩ := (exact_order_threshold M).1
  refine ⟨⟨F,n,h⟩,?_⟩
  rintro _ ⟨G,b,rfl⟩
  exact le_of_not_gt fun t => b (gap_lt t)

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.order_retraction
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.order_application
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.gap_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.unrestricted_order_threshold
