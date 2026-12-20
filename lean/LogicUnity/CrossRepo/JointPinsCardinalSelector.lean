import LogicUnity.CrossRepo.JointPinsCardinalSpectrum

/-!
# A lower bound from unary subsets of the measured order

A selector for a family of measure-one sets chooses a point above each
input almost everywhere and visits each set almost everywhere. We do
not require the same exceptional set for all members. The least size
of a family with no selector controls arbitrary simultaneous tests of
the second coordinate.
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

variable {c : Cardinal.{u}}

def Selects (M : NormalMeasure Ω) (A : Set (Set Ω)) (f : Ω → Ω) : Prop :=
  {a | a < f a} ∈ M.U ∧ ∀ T ∈ A, {a | f a ∈ T} ∈ M.U

def obstruction (M : NormalMeasure Ω) : Set Cardinal.{u} :=
  {c | ∃ A : Set (Set Ω), #A = c ∧ (∀ T ∈ A, T ∈ M.U) ∧ ¬ ∃ f, Selects M A f}

noncomputable def selectorSize (M : NormalMeasure Ω) := sInf (obstruction M)

theorem selector_small {A : Set (Set Ω)} (u : ∀ T ∈ A, T ∈ M.U) (m : #A ≤ #Ω) :
    ∃ f, Selects M A f := by
  classical
  obtain ⟨e⟩ := m
  let H (a : Ω) := Function.extend e Subtype.val (fun _ => Set.univ) a
  have t (a : Ω) : H a ∈ M.U := by
    by_cases h : a ∈ Set.range e
    · obtain ⟨x,rfl⟩ := h
      rw [show H (e x) = x.val from e.injective.extend_apply _ _ _]
      exact u _ x.property
    have v : ¬∃ x, e x = a := h
    simp only [H,Function.extend,dif_neg v]
    exact Filter.univ_mem
  choose f hf l using (fun a => M.above (M.diag H t) a)
  refine ⟨f,Filter.mem_of_superset Filter.univ_mem (fun a _ => l a),?_⟩
  intro T h
  let i : A := ⟨T,h⟩
  refine Filter.mem_of_superset (M.tail (e i)) fun a v => ?_
  have w := hf a (e i) (lt_trans v (l a))
  rw [show H (e i) = T from e.injective.extend_apply _ _ _] at w
  exact w

variable (M)

theorem selector_cofinal_bound :
    ∃ c ∈ obstruction M, c ≤ Order.cof D := by
  obtain ⟨A,h,l⟩ := Order.exists_cof_eq D
  choose g hg using fun x : A => unaryAt_cofinal_below_nextSeed M 0 x.val.property
  let T (x : A) := {b : Ω | ∀ a < b, g x a < b}
  have u (x : A) : T x ∈ M.U := M.diag (fun a => Set.Ioi (g x a)) (fun _ => M.tail _)
  refine ⟨#(Set.range T),⟨Set.range T,rfl,?_,?_⟩,mk_range_le.trans_eq l⟩
  · rintro _ ⟨x,rfl⟩
    exact u x
  rintro ⟨f,w,v⟩
  obtain ⟨x,b,p⟩ := h ⟨unaryAt M 0 f,unaryAt_lt_nextSeed M 0 f⟩
  let z : A := ⟨x,b⟩
  have q : unaryAt M 0 (g z) < unaryAt M 0 f := by
    apply unary_lt.mpr
    exact Filter.mem_of_superset (M.U.inter_mem w (v _ (Set.mem_range_self z)))
      fun a t => t.2 a t.1
  exact ((hg z).1.trans q).not_ge p

theorem selector_exact : IsLeast (obstruction M) (selectorSize M) := by
  obtain ⟨c,h,_⟩ := selector_cofinal_bound M
  exact ⟨csInf_mem ⟨c,h⟩,fun _ w => csInf_le' w⟩

theorem selector_bounds : #Ω < selectorSize M ∧ selectorSize M ≤ Order.cof D := by
  obtain ⟨c,w,t⟩ := selector_cofinal_bound M
  refine ⟨lt_of_not_ge ?_,((selector_exact M).2 w).trans t⟩
  intro b
  obtain ⟨A,h,u,r⟩ := (selector_exact M).1
  exact r (selector_small u (h.trans_le b))

variable {M}

/-- For a small family of binary conditions, the first diagonal
intersection removes dependence on the smaller coordinate. -/
theorem selector_binary {α : Type u} (b : #α < selectorSize M) (Q : α → Ω → Ω → Prop)
    (u : ∀ i, {a | {x | Q i a x} ∈ M.U} ∈ M.U) :
    ∃ f : Ω → Ω, {a | a < f a} ∈ M.U ∧ ∀ i, {a | Q i a (f a)} ∈ M.U := by
  let T (i : α) := {x | ∀ a < x, {y | Q i a y} ∈ M.U → Q i a x}
  have good (i : α) : T i ∈ M.U := by
    refine M.diag (fun a => {x | {y | Q i a y} ∈ M.U → Q i a x}) ?_
    intro a
    by_cases h : {y | Q i a y} ∈ M.U
    · exact Filter.mem_of_superset h fun _ v _ => v
    exact Filter.mem_of_superset Filter.univ_mem fun _ _ t => (h t).elim
  have ok : ∃ f, Selects M (Set.range T) f := by
    by_contra n
    have w : #(Set.range T) ∈ obstruction M :=
      ⟨Set.range T,rfl,by rintro _ ⟨i,rfl⟩;exact good i,n⟩
    exact (mk_range_le.trans_lt b).not_ge ((selector_exact M).2 w)
  obtain ⟨f,l,m⟩ := ok
  refine ⟨f,l,fun i => ?_⟩
  exact Filter.mem_of_superset
    (M.U.inter_mem (M.U.inter_mem l (u i)) (m _ (Set.mem_range_self i)))
    fun a v => v.2 a v.1.1 v.1.2

theorem selector_binary_iff :
    c < selectorSize M ↔ ∀ (α : Type u), #α ≤ c → ∀ (Q : α → Ω → Ω → Prop),
      (∀ i, {a | {x | Q i a x} ∈ M.U} ∈ M.U) →
      ∃ f : Ω → Ω, ∀ i, {a | Q i a (f a)} ∈ M.U := by
  constructor
  · intro h α m Q u
    obtain ⟨f,_,v⟩ := selector_binary (m.trans_lt h) Q u
    exact ⟨f,v⟩
  intro h
  by_contra! b
  obtain ⟨A,e,u,n⟩ := (selector_exact M).1
  have ne : A.Nonempty := by
    by_contra w
    haveI := infinite_base M
    apply n
    apply selector_small u
    rw [Set.not_nonempty_iff_eq_empty.mp w]
    simp
  let Q (i : A) (a x : Ω) := a < x ∧ x ∈ i.val
  obtain ⟨f,v⟩ := h A (e.trans_le b) Q fun i =>
    Filter.mem_of_superset Filter.univ_mem fun a _ => M.U.inter_mem (M.tail a) (u _ i.property)
  obtain ⟨T,t⟩ := ne
  exact n ⟨f,Filter.mem_of_superset (v ⟨T,t⟩) (fun _ w => w.1),
    fun B hb => Filter.mem_of_superset (v ⟨B,hb⟩) fun _ w => w.2⟩

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.selector_small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.selector_cofinal_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.selector_exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.selector_bounds
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.selector_binary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.selector_binary_iff
