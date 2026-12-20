import LogicUnity.CrossRepo.JointPinsCardinalUnion

/-!
# A lower bound independent of the choice of normal measure

Use the generalized pseudointersection number of the base order.
Every fewer than κ members of a measure-one family have unbounded
intersection. An unbounded pseudointersection gives one selector by
choosing its next point above each argument.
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

def StrongIntersection (A : Set (Set Ω)) : Prop :=
  ∀ B ⊆ A, #B < #Ω → ∀ a : Ω, ∃ b > a, ∀ T ∈ B, b ∈ T

def HasPseudo (A : Set (Set Ω)) : Prop :=
  ∃ C : Set Ω, (∀ a : Ω, ∃ b ∈ C, a < b) ∧ ∀ T ∈ A, ∃ a, ∀ b ∈ C, a < b → b ∈ T

def pseudoFailures (Ω : Type u) [LinearOrder Ω] : Set Cardinal.{u} :=
  {c | ∃ A : Set (Set Ω), #A = c ∧ StrongIntersection A ∧ ¬ HasPseudo A}

noncomputable def pseudoNumber (Ω : Type u) [LinearOrder Ω] := sInf (pseudoFailures Ω)

variable {A : Set (Set Ω)}

theorem selector_of_pseudo (M : NormalMeasure Ω) (h : HasPseudo A) :
    ∃ f, Selects M A f := by
  obtain ⟨C,t,u⟩ := h
  choose f p l using t
  refine ⟨f,Filter.mem_of_superset Filter.univ_mem (fun a _ => l a),?_⟩
  intro T m
  obtain ⟨a,v⟩ := u T m
  exact Filter.mem_of_superset (M.tail a) fun x b => v _ (p x) (lt_trans b (l x))

theorem bounded_index (M : NormalMeasure Ω) {X : Type u} (b : #X < #Ω) :
    ∃ a : Ω, Nonempty (X ↪ Set.Iio a) := by
  obtain ⟨a,v⟩ := Ordinal.typein_surj (α:=Ω) (· < ·)
    ((ord_strictMono b).trans_eq (base_order_type (M:=M)))
  have t : #(Set.Iio a) = #X := by
    change (Ordinal.typein (α:=Ω) (· < ·) a).card = #X
    rw [v,card_ord]
  exact ⟨a,t.symm.le⟩

theorem small_intersection (u : ∀ T ∈ A, T ∈ M.U) (b : #A < #Ω) :
    {x | ∀ T ∈ A, x ∈ T} ∈ M.U := by
  classical
  obtain ⟨a,⟨i⟩⟩ := bounded_index M b
  let e : A ↪ Ω := i.trans (Function.Embedding.subtype _)
  let Q := Function.extend e Subtype.val (fun _ => Set.univ)
  have t (z : Ω) : Q z ∈ M.U := by
    by_cases w : z ∈ Set.range e
    · obtain ⟨d,rfl⟩ := w
      rw [show Q (e d) = d.val from e.injective.extend_apply _ _ _]
      exact u _ d.property
    have n : ¬ ∃ x, e x = z := w
    simp only [Q,Function.extend,dif_neg n]
    exact Filter.univ_mem
  refine Filter.mem_of_superset (M.U.inter_mem (M.tail a) (M.diag Q t)) ?_
  rintro x ⟨h,v⟩ T m
  let p : A := ⟨T,m⟩
  have l : e p < a := (i p).property
  have w := v (e p) (l.trans h)
  rw [show Q (e p) = T from e.injective.extend_apply _ _ _] at w
  exact w

theorem strong_of_large (u : ∀ T ∈ A, T ∈ M.U) : StrongIntersection A := by
  intro B t b a
  obtain ⟨p,m,l⟩ := M.above (small_intersection (M:=M) (fun T h => u T (t h)) b) a
  exact ⟨p,l,m⟩

theorem small_pseudo (M : NormalMeasure Ω) (u : StrongIntersection A) (b : #A ≤ #Ω) :
    HasPseudo A := by
  classical
  obtain ⟨e⟩ := b
  let R (a : Ω) := {T | ∃ p : A, p.val = T ∧ e p < a}
  have sub (a : Ω) : R a ⊆ A := by
    rintro T ⟨p,rfl,_⟩
    exact p.property
  have m (a : Ω) : #(R a) < #Ω := by
    let f (p : R a) : Set.Iio a := ⟨e ⟨p.val,sub a p.property⟩,by
      obtain ⟨w,v,l⟩ := p.property
      have q : (⟨p.val,sub a p.property⟩ : A) = w := Subtype.ext v.symm
      exact lt_of_eq_of_lt (congrArg e q) l⟩
    have t : Function.Injective f := by
      intro p q h
      exact Subtype.ext (congrArg (fun t : A => t.val) (e.injective (congrArg Subtype.val h)))
    exact (mk_le_of_injective t).trans_lt (mk_Iio_lt a (base_order_type (M:=M)))
  choose f hf v using fun a => u (R a) (sub a) (m a) a
  refine ⟨Set.range f,fun a => ⟨f a,Set.mem_range_self _,hf a⟩,?_⟩
  intro T h
  let p : A := ⟨T,h⟩
  obtain ⟨y,_,l⟩ := M.above Filter.univ_mem (e p)
  obtain ⟨z,g⟩ := bounded_box M 1 (fun r => f (r 0)) y
  refine ⟨z,?_⟩
  rintro _ ⟨a,rfl⟩ w
  have t : e p < a := by
    by_contra! q
    exact w.asymm (g (fun _ => a) fun _ => q.trans_lt l)
  exact v a T ⟨p,rfl,t⟩

variable (M)

theorem selector_pseudo_failure : selectorSize M ∈ pseudoFailures Ω := by
  obtain ⟨A,e,u,n⟩ := (selector_exact M).1
  exact ⟨A,e,strong_of_large u,fun h => n (selector_of_pseudo M h)⟩

include M in
theorem pseudo_exact : IsLeast (pseudoFailures Ω) (pseudoNumber Ω) :=
  ⟨csInf_mem ⟨_,selector_pseudo_failure M⟩,fun _ h => csInf_le' h⟩

theorem cardinal_chain :
    #Ω < pseudoNumber Ω ∧ pseudoNumber Ω ≤ selectorSize M ∧
      selectorSize M ≤ threshold M ∧ threshold M ≤ Order.cof D ∧ Order.cof D ≤ 2 ^ #Ω := by
  have w := pseudo_exact (M:=M)
  refine ⟨lt_of_not_ge ?_,w.2 (selector_pseudo_failure M),selector_le_threshold M,
    (threshold_bounds M).2,seed_cof_upper M⟩
  intro b
  obtain ⟨A,e,u,n⟩ := w.1
  exact n (small_pseudo M u (e.trans_le b))

theorem exact_of_pseudo (b : Order.cof D ≤ pseudoNumber Ω) :
    IsLeast {c | SignedFailure M c} (Order.cof D) := by
  obtain ⟨_,l,m,v,_⟩ := cardinal_chain M
  rw [←le_antisymm v (b.trans (l.trans m))]
  exact signed_exact M

theorem exact_of_max_pseudo (b : pseudoNumber Ω = 2 ^ #Ω) :
    threshold M = 2 ^ #Ω ∧ Order.cof D = 2 ^ #Ω := by
  obtain ⟨_,l,m,v,t⟩ := cardinal_chain M
  have h := b.symm.trans_le (l.trans m)
  exact ⟨le_antisymm (v.trans t) h,le_antisymm t (h.trans v)⟩

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.small_intersection
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.small_pseudo
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.pseudo_exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.cardinal_chain
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.exact_of_pseudo
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.exact_of_max_pseudo
