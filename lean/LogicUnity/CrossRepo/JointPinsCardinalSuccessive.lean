import LogicUnity.CrossRepo.JointPinsCardinalInterpolation

/-!
# A well-ordered sequence of selectors

Recursion uses fewer than the selector size many tests at each step.
The order type of the labels may exceed the order type of the base.
Diagonal intersection then gives simultaneous comparisons below each
index, with a single exceptional set independent of the labels.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

variable {α ι : Type u}

theorem selector_sum (h : #α < selectorSize M) (k : #ι < selectorSize M) :
    #(α ⊕ ι) < selectorSize M := by
  haveI := infinite_base M
  rw [mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  let c := max (#Ω) (max (#α) (#ι))
  have l : ℵ₀ ≤ c := (aleph0_le_mk Ω).trans (le_max_left _ _)
  exact (add_le_of_le l ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
      (max_lt (selector_bounds M).1 (max_lt h k))

theorem successive [LinearOrder α] [WellFoundedLT α] (b : #α ≤ #Ω)
    (A : α → Ω → Ω) (l : #ι < selectorSize M)
    (T : ι → Set Ω) (h : ∀ i, T i ∈ M.U) :
    ∃ B : α → Ω → Ω,
      (∀ a, {z | A a z < B a z ∧ RegularCut (B a z)} ∈ M.U) ∧
      (∀ a c, a < c → {z | B a z < B c z} ∈ M.U) ∧
      (∀ a i, {z | B a z ∈ T i} ∈ M.U) := by
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  have l' := (selector_bounds M).1
  have bound := selector_sum l (selector_sum l' (b.trans_lt l'))
  have next (a : α) (w : ∀ p, p < a → Ω → Ω) :
      ∃ f : Ω → Ω, {z | A a z < f z ∧ RegularCut (f z)} ∈ M.U ∧
        (∀ p, ∀ e : p < a, {z | w p e z < f z} ∈ M.U) ∧
        (∀ i, {z | f z ∈ T i} ∈ M.U) := by
    let Q : ι ⊕ Ω ⊕ α → Ω → Ω → Prop
      | .inl i, _, y => y ∈ T i
      | .inr (.inl _), z, y => A a z < y ∧ RegularCut y
      | .inr (.inr p), z, y => ∀ e : p < a, w p e z < y
    have u (i z) : {y | Q i z y} ∈ M.U := by
      rcases i with i|i|p
      · exact h i
      · exact M.U.inter_mem (M.tail _) (regular_cuts M)
      by_cases e : p < a
      · exact Filter.mem_of_superset (M.tail (w p e z)) fun _ v _ => v
      exact Filter.mem_of_superset Filter.univ_mem fun _ _ v => (e v).elim
    obtain ⟨f,_,r⟩ := selector_binary bound Q (fun i =>
      Filter.mem_of_superset Filter.univ_mem fun z _ => u i z)
    exact ⟨f,r (.inr (.inl d)),fun p e =>
      Filter.mem_of_superset (r (.inr (.inr p))) fun _ v => v e,fun i => r (.inl i)⟩
  let W : WellFounded ((· < ·) : α → α → Prop) := wellFounded_lt
  let step (a : α) (w : ∀ p, p < a → Ω → Ω) := (next a w).choose
  let B := W.fix step
  have e (a) : B a = step a (fun p _ => B p) := W.fix_eq step a
  refine ⟨B,fun a => ?_,fun a c v => ?_,fun a i => ?_⟩
  · rw [e a]
    exact (next a (fun p _ => B p)).choose_spec.1
  · rw [e c]
    exact (next c (fun p _ => B p)).choose_spec.2.1 a v
  rw [e a]
  exact (next a (fun p _ => B p)).choose_spec.2.2 i

theorem diagonal (e : α ↪ Ω) {F : α → Set Ω} (h : ∀ i, F i ∈ M.U) :
    {z | ∀ i, e i < z → z ∈ F i} ∈ M.U := by
  classical
  let H := Function.extend e F (fun _ => Set.univ)
  have t (x : Ω) : H x ∈ M.U := by
    by_cases w : x ∈ Set.range e
    · obtain ⟨p,rfl⟩ := w
      rw [show H (e p) = F p from e.injective.extend_apply _ _ _]
      exact h p
    have n : ¬∃ p, e p = x := w
    simp only [H,Function.extend,dif_neg n]
    exact Filter.univ_mem
  refine Filter.mem_of_superset (M.diag _ t) fun x u p l => ?_
  rw [←show H (e p) = F p from e.injective.extend_apply _ _ _]
  exact u _ l

theorem diagonal_mono [LinearOrder α] (e : α ↪ Ω) {F : α → Ω → Ω}
    (v : ∀ a b, a < b → {z | F a z < F b z} ∈ M.U) :
    {z | ∀ a, e a < z → ∀ b, e b < z → a < b → F a z < F b z} ∈ M.U := by
  refine diagonal e fun a => diagonal e fun b => ?_
  by_cases h : a < b
  · exact Filter.mem_of_superset (v _ _ h) fun _ w _ => w
  exact Filter.mem_of_superset Filter.univ_mem fun _ _ w => (h w).elim

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.selector_sum
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.successive
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.diagonal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.diagonal_mono
