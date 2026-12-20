import LogicUnity.CrossRepo.JointPinsCardinalSlices

/-!
# Every omitted point induces a cut of the same cofinality

A slice is an element of the original iterate. The values of the
slices below a fixed point give a cofinal family below the first
shift. A second slicing lets the size of the first coordinate's test
vary over the base. Thus the ordering of unary functions modulo the
measure bounds the tests at every omitted point.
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

/-- Almost every slice returns below the point after shifting.
The strict upper bounds in the range have a least one if any exist. -/
theorem returning (p : I) : {a | j (slice p a) ≤ p} ∈ M.U := by
  let T := {z : I | p < j z}
  by_cases h : T.Nonempty
  · have m := wellFounded_lt.min_mem T h
    refine Filter.mem_of_superset (lt_up.mp m) fun a ha => ?_
    change j (slice p a) ≤ p
    exact le_of_not_gt fun hp => wellFounded_lt.not_lt_min T hp ha
  refine Filter.mem_of_superset Filter.univ_mem fun a _ => ?_
  change j (slice p a) ≤ p
  exact le_of_not_gt fun b => h ⟨_,b⟩

theorem slice_bounded (p : I) (b : Ω) :
    ∃ q : I, j q ≤ p ∧ ∀ i < b, j (slice p i) ≤ p → slice p i ≤ q := by
  let H (i : Ω) := {a | j (slice p i) ≤ p → slice p i ≤ slice p a}
  have U (i : Ω) : H i ∈ M.U := by
    by_cases h : j (slice p i) ≤ p
    · rcases h.eq_or_lt with e|l
      · have t := slice_up (slice p i)
        rw [e] at t
        exact Filter.mem_of_superset t fun a ha _ => le_of_eq (Eq.symm ha)
      exact Filter.mem_of_superset (up_lt.mp l) fun a ha _ => le_of_lt ha
    exact Filter.mem_of_superset Filter.univ_mem fun _ _ l => (h l).elim
  obtain ⟨a,⟨u,v⟩,l⟩ := M.above (M.U.inter_mem (returning p) (M.diag H U)) b
  exact ⟨slice p a,u,fun i hi => v i (hi.trans l)⟩

/-- A bounded test of the lower cut of any point can be realized
simultaneously. The bound is a unary function on the base. -/
theorem controlled (x : I) :
    ∃ Q : (Ω → Ω) → I, (∀ g, k (Q g) ≤ x) ∧
      ∀ z, k z < x → ∃ f : Ω → Ω, ∀ g, unaryAt M 0 f < unaryAt M 0 g → z < Q g := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  choose P hP wP using (fun (a b : Ω) => slice_bounded (slice x a) b)
  choose Q hQ using (fun g : Ω → Ω => assemble (fun a => P a (g a)))
  refine ⟨Q,?_,?_⟩
  · intro g
    apply le_of_not_gt
    intro h
    obtain ⟨a,⟨u,v⟩,w⟩ := M.U.nonempty_of_mem
      (M.U.inter_mem (M.U.inter_mem (slice_lt h) (slice_k (Q g))) (hQ g))
    simp only [Set.mem_setOf_eq] at u v w
    rw [v,w] at u
    exact (hP a (g a)).not_gt u
  intro z h
  let R (a i : Ω) := slice z a < slice (slice x a) i ∧ j (slice (slice x a) i) ≤ slice x a
  have w (a : Ω) (ha : j (slice z a) < slice x a) : ∃ i, R a i :=
    M.U.nonempty_of_mem (M.U.inter_mem (up_lt.mp ha) (returning _))
  let f (a : Ω) := if ha : j (slice z a) < slice x a then (w a ha).choose else d
  have good : {a | R a (f a)} ∈ M.U := by
    refine Filter.mem_of_superset (k_lt.mp h) fun a ha => ?_
    change R a (f a)
    rw [show f a = (w a ha).choose from dif_pos ha]
    exact (w a ha).choose_spec
  refine ⟨f, fun g hg => slice_lt_iff.mpr ?_⟩
  refine Filter.mem_of_superset (M.U.inter_mem
    (M.U.inter_mem good (unary_lt.mp hg)) (hQ g)) ?_
  rintro a ⟨⟨⟨l,u⟩,i⟩,e⟩
  exact lt_of_lt_of_eq (l.trans_le (wP a (g a) (f a) i u)) (Eq.symm e)

theorem unary_bound {A : Type u} (h : #A < Order.cof D)
    (f : A → Ω → Ω) : ∃ g : Ω → Ω, ∀ a, unaryAt M 0 (f a) < unaryAt M 0 g := by
  let r (a : A) : D := ⟨unaryAt M 0 (f a), unaryAt_lt_nextSeed M 0 (f a)⟩
  have n : ¬ IsCofinal (Set.range r) :=
    fun t => h.not_ge ((Order.cof_le t).trans mk_range_le)
  unfold IsCofinal at n
  push Not at n
  obtain ⟨p,hp⟩ := n
  obtain ⟨g,l,_⟩ := unaryAt_cofinal_below_nextSeed M 0 p.property
  exact ⟨g, fun a => lt_trans (show r a < p from hp _ ⟨a,rfl⟩) l⟩

/-- The common upper bound can be chosen below the cut even when
the specified point is in the range of the shift. -/
theorem bound_family {A : Type u} (small : #A < Order.cof D) (x : I)
    (z : A → I) (hz : ∀ a, k (z a) < x) :
    ∃ q, k q ≤ x ∧ ∀ a, z a < q := by
  obtain ⟨Q,u,w⟩ := controlled x
  choose f hf using fun a => w (z a) (hz a)
  obtain ⟨g,v⟩ := unary_bound small f
  exact ⟨Q g,u g,fun a => hf a g (v a)⟩

def lowerCut (x : I) := {z : I | k z < x}

theorem cut_cof {x : I} (e : x ∉ Set.range k) :
    Order.cof (lowerCut x) = Order.cof D := by
  have strict (q : I) (b : k q ≤ x) : k q < x :=
    lt_of_le_of_ne b (fun i => e ⟨q,i⟩)
  apply le_antisymm
  · obtain ⟨Q,u,w⟩ := controlled x
    obtain ⟨A,h,l⟩ := Order.exists_cof_eq D
    choose g hg using fun a : A => unaryAt_cofinal_below_nextSeed M 0 a.val.property
    let R (a : A) : lowerCut x := ⟨Q (g a), strict _ (u _)⟩
    have v : IsCofinal (Set.range R) := by
      intro z
      obtain ⟨f,b⟩ := w _ z.property
      obtain ⟨p,m,t⟩ := h ⟨unaryAt M 0 f,unaryAt_lt_nextSeed M 0 f⟩
      exact ⟨R ⟨p,m⟩,⟨_,rfl⟩,(b _ (lt_of_le_of_lt t (hg ⟨p,m⟩).1)).le⟩
    exact (Order.cof_le v).trans (mk_range_le.trans_eq l)
  obtain ⟨A,h,l⟩ := Order.exists_cof_eq (lowerCut x)
  by_contra! m
  obtain ⟨q,b,u⟩ := bound_family (l.trans_lt m) x (fun a : A => a.val.val)
    fun a => a.val.property
  obtain ⟨p,i,g⟩ := h ⟨q,strict q b⟩
  exact (u ⟨p,i⟩).not_ge g

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.returning
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.slice_bounded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.controlled
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.unary_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.bound_family
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.cut_cof
