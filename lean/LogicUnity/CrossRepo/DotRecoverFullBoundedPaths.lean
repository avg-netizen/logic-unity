import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Countable

namespace LogicUnity.CrossRepo.DotRecoverFullBoundedPaths
open Function
variable {α : Type*} [LinearOrder α] [WellFoundedLT α]

/-- Least upper bound of a bounded set in a well-order. No top
of the ambient ordinal domain is needed. -/
noncomputable def bsup (X : Set α) (B : BddAbove X) : α :=
  WellFounded.min wellFounded_lt (upperBounds X) B

theorem bsup_lub (X : Set α) (B : BddAbove X) : IsLUB X (bsup X B) :=
  ⟨WellFounded.min_mem wellFounded_lt _ _,fun y H=>
    le_of_not_gt (fun N=>WellFounded.not_lt_min wellFounded_lt _ H N)⟩

/-- A left adjoint preserves every existing bounded supremum,
even in a rank that has no top ordinal. -/
theorem adjoint_lub {f g : α→α} (H : ∀ x y,f x≤y↔x≤g y)
    {X : Set α} {u : α} (U : IsLUB X u) : IsLUB (f '' X) (f u) := by
  constructor
  · rintro _ ⟨x,X,rfl⟩
    exact (H _ _).mpr ((U.1 X).trans ((H _ _).mp le_rfl))
  · intro y Y
    apply (H _ _).mpr
    apply U.2
    intro x X
    exact (H _ _).mp (Y ⟨x,X,rfl⟩)

theorem adjoint_mono {f g : α→α} (H : ∀ x y,f x≤y↔x≤g y) : Monotone f :=
  fun x y L=>(H _ _).mpr (L.trans ((H _ _).mp le_rfl))

structure Graph (I : Type*) where
  Edge : I→I→Type*
  map : ∀ {i j},Edge i j→α→α
  right : ∀ {i j},Edge i j→α→α
  adjoint : ∀ {i j} (e : Edge i j) x y,map e x≤y↔x≤right e y

namespace Graph
variable {I : Type*} (G : Graph I (α:=α))

def Solves (x : I→α) : Prop := ∀ i j (e : G.Edge i j),G.map e (x i)≤x j

inductive Path (p : I) : I→Type _
  | nil : Path p p
  | snoc {i j : I} : Path p i→G.Edge i j→Path p j

def walk {p i : I} (t : α) : G.Path p i→α
  | .nil => t
  | .snoc l e => G.map e (walk t l)

def values (p : I) (t : α) (j : I) : Set α := Set.range (fun l : G.Path p j=>G.walk t l)

def Bounded (p : I) (t : α) : Prop := ∀ j,BddAbove (G.values p t j)

noncomputable def column (p : I) (t : α) (B : G.Bounded p t) (j : I) : α :=
  bsup (G.values p t j) (B j)

theorem column_lub (p : I) (t : α) (B : G.Bounded p t) (j : I) :
    IsLUB (G.values p t j) (G.column p t B j) := bsup_lub _ _

theorem column_seed (p : I) (t : α) (B : G.Bounded p t) : t≤G.column p t B p :=
  (G.column_lub p t B p).1 ⟨.nil,rfl⟩

theorem walk_le {p i : I} {t : α} {x : I→α} (X : G.Solves x) (L : t≤x p)
    (l : G.Path p i) : G.walk t l≤x i := by
  induction l with
  | nil => exact L
  | snoc l e IH => exact ((adjoint_mono (G.adjoint e)) IH).trans (X _ _ e)

theorem bounded_of_solution {x : I→α} (X : G.Solves x) (p : I) {t : α} (L : t≤x p) :
    G.Bounded p t :=
  fun j=>⟨x j,by rintro _ ⟨l,rfl⟩;exact G.walk_le X L l⟩

theorem column_le {x : I→α} (X : G.Solves x) (p : I) {t : α} (L : t≤x p)
    (B : G.Bounded p t) (j : I) : G.column p t B j≤x j :=
  (G.column_lub p t B j).2 (by rintro _ ⟨l,rfl⟩;exact G.walk_le X L l)

/-- The supremum of all finite paths is an actual unbounded
ordinal solution whenever the path families are bounded. -/
theorem column_solves (p : I) (t : α) (B : G.Bounded p t) :
    G.Solves (G.column p t B) := by
  intro i j e
  apply (adjoint_lub (G.adjoint e) (G.column_lub p t B i)).2
  rintro _ ⟨_,⟨l,rfl⟩,rfl⟩
  exact (G.column_lub p t B j).1 ⟨.snoc l e,rfl⟩

noncomputable def ownColumn {x : I→α} (X : G.Solves x) (p j : I) : α :=
  G.column p (x p) (G.bounded_of_solution X p le_rfl) j

theorem own_lub {x : I→α} (X : G.Solves x) (j : I) :
    IsLUB (Set.range (fun p=>G.ownColumn X p j)) (x j) := by
  constructor
  · rintro _ ⟨p,rfl⟩
    exact G.column_le X p le_rfl _ j
  · intro u U
    exact (G.column_seed j (x j) _).trans (U ⟨j,rfl⟩)

/-- Any strict comparison holding on a weak solution is already
strict on a single-seed column bounded by that solution. No
multivariable fixed point or strict threshold is needed. -/
theorem strict_own {x : I→α} (X : G.Solves x) {i j : I}
    {f g rf rg : α→α} (F : ∀ x y,f x≤y↔x≤rf y)
    (H : ∀ x y,g x≤y↔x≤rg y) (L : f (x i)<g (x j)) :
    ∃ p,f (G.ownColumn X p i)<g (G.ownColumn X p j) := by
  by_contra! N
  apply L.not_ge
  apply (adjoint_lub H (G.own_lub X j)).2
  rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
  exact (N p).trans ((adjoint_lub F (G.own_lub X i)).1 ⟨_,⟨p,rfl⟩,rfl⟩)

/-- If path values of two columns are compared pointwise and
one side has a value strictly above the other's supremum, that
strict witness is a path word, not a transfinite expression. -/
theorem strict_path_forward {p i j : I} {t : α} (B : G.Bounded p t)
    {f g rf rg : α→α} (F : ∀ x y,f x≤y↔x≤rf y)
    (H : ∀ x y,g x≤y↔x≤rg y)
    (L : f (G.column p t B i)<g (G.column p t B j)) :
    ∃ q : G.Path p j,∀ r : G.Path p i,f (G.walk t r)<g (G.walk t q) := by
  have E : ∃ q : G.Path p j,f (G.column p t B i)<g (G.walk t q) := by
    by_contra! N
    apply L.not_ge
    apply (adjoint_lub H (G.column_lub p t B j)).2
    rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
    exact N q
  obtain ⟨q,Q⟩:=E
  exact ⟨q,fun r=>((adjoint_lub F (G.column_lub p t B i)).1 ⟨_,⟨r,rfl⟩,rfl⟩).trans_lt Q⟩

/-- The reverse implication needs exactly a non-countable-
approach boundary at the larger path value. This is why the
choice of an uncountable-cofinality seed is useful. -/
theorem strict_path_backward {p i j : I} {t : α} (B : G.Bounded p t)
    {f g rf rg : α→α} (F : ∀ x y,f x≤y↔x≤rf y)
    (H : ∀ x y,g x≤y↔x≤rg y) (q : G.Path p j)
    (Large : ∀ X : Set α,X.Countable→(∀ x∈X,x<g (G.walk t q))→
      ∃ u<g (G.walk t q),∀ x∈X,x≤u)
    [Countable (G.Path p i)] (R : ∀ r : G.Path p i,f (G.walk t r)<g (G.walk t q)) :
    f (G.column p t B i)<g (G.column p t B j) := by
  have Count : (f '' G.values p t i).Countable := (Set.countable_range _).image _
  obtain ⟨u,U,Bound⟩:=Large _ Count (by rintro _ ⟨_,⟨r,rfl⟩,rfl⟩;exact R r)
  have L := (adjoint_lub F (G.column_lub p t B i)).2 Bound
  exact (L.trans_lt U).trans_le ((adjoint_lub H (G.column_lub p t B j)).1 ⟨_,⟨q,rfl⟩,rfl⟩)

#print axioms adjoint_lub
#print axioms Graph.column_solves
#print axioms Graph.strict_own
#print axioms Graph.strict_path_backward
end Graph
end LogicUnity.CrossRepo.DotRecoverFullBoundedPaths
