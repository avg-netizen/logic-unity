import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Countable
namespace LogicUnity.CrossRepo.DotRecoverFullWeakPaths
open Function
variable {α : Type*} [CompleteLinearOrder α]

/-- Adjoints, including weak inverse thresholds and lower
ordinal actions, preserve all suprema. -/
def SupPreserving (f : α→α) : Prop := ∀ S : Set α,f (sSup S)=sSup (f '' S)

theorem sup_mono {f : α→α} (F : SupPreserving f) : Monotone f := by
  intro x y L
  have E : sSup ({x,y}:Set α)=y := by
    apply le_antisymm
    · exact sSup_le (by rintro a (rfl|rfl);exact L;exact le_rfl)
    · exact le_sSup (by simp)
  rw [←E,F]
  exact le_sSup ⟨x,by simp,rfl⟩

theorem adjoint_sup {f g : α→α} (H : ∀ x y,f x≤y↔x≤g y) :
    SupPreserving f := by
  intro S
  apply le_antisymm
  · apply (H _ _).mpr
    apply sSup_le
    intro x X
    exact (H _ _).mp (le_sSup ⟨x,X,rfl⟩)
  · apply sSup_le
    rintro _ ⟨x,X,rfl⟩
    exact (H _ _).mpr ((le_sSup X).trans ((H _ _).mp le_rfl))

theorem sup_comp {f g : α→α} (F : SupPreserving f) (G : SupPreserving g) :
    SupPreserving (f∘g) := by
  intro S
  rw [Function.comp_apply,G,F,Set.image_image];rfl

/-- A directed multigraph of weak requirements. Every edge
carries a supremum-preserving unary lower-bound operator.
Parallel edges need not be merged or chosen. -/
structure Graph (I : Type*) where
  Edge : I→I→Type*
  map : ∀ {i j},Edge i j→α→α
  sup : ∀ {i j} (e : Edge i j),SupPreserving (map e)

namespace Graph
variable {I : Type*} (G : Graph I (α:=α))

def Solves (x : I→α) : Prop := ∀ i j (e : G.Edge i j),G.map e (x i)≤x j

inductive Path (p : I) : I→Type _
  | nil : Path p p
  | snoc {i j : I} : Path p i→G.Edge i j→Path p j

def walk {p i : I} (t : α) : G.Path p i→α
  | .nil => t
  | .snoc l e => G.map e (walk t l)

noncomputable def column (p : I) (t : α) (i : I) : α :=
  sSup (Set.range (fun l : G.Path p i=>G.walk t l))

theorem column_seed (p : I) (t : α) : t≤G.column p t p :=
  le_sSup ⟨.nil,rfl⟩

/-- Exact path-sup solution. There is no transfinite iteration
past the supremum of finite paths when all edge maps preserve
suprema. -/
theorem column_solves (p : I) (t : α) : G.Solves (G.column p t) := by
  intro i j e
  unfold column
  rw [G.sup e]
  apply sSup_le
  rintro _ ⟨_,⟨l,rfl⟩,rfl⟩
  exact le_sSup ⟨.snoc l e,rfl⟩

theorem walk_le {p i : I} {t : α} {x : I→α} (X : G.Solves x) (L : t≤x p)
    (l : G.Path p i) : G.walk t l≤x i := by
  induction l with
  | nil => exact L
  | snoc l e IH => exact ((sup_mono (G.sup e)) IH).trans (X _ _ e)

theorem column_le {p : I} {t : α} {x : I→α} (X : G.Solves x) (L : t≤x p) :
    ∀ j,G.column p t j≤x j := by
  intro j
  apply sSup_le
  rintro _ ⟨l,rfl⟩
  exact G.walk_le X L l

/-- Every weak solution is a pointwise supremum of single-seed
columns, one for each of its own coordinate values. -/
theorem solution_columns {x : I→α} (X : G.Solves x) (j : I) :
    x j=sSup (Set.range (fun p=>G.column p (x p) j)) := by
  apply le_antisymm
  · exact (G.column_seed j (x j)).trans (le_sSup ⟨j,rfl⟩)
  · apply sSup_le
    rintro _ ⟨p,rfl⟩
    exact G.column_le X le_rfl j

/-- Any strict comparison realized by a weak solution is
already realized by a SINGLE column (and that column is bounded
by the original solution). This uses supremum preservation of
the two comparison maps, not continuity of strict thresholds. -/
theorem strict_column {x : I→α} (X : G.Solves x) {i j : I}
    {f g : α→α} (F : SupPreserving f) (H : SupPreserving g)
    (L : f (x i)<g (x j)) :
    ∃ p,f (G.column p (x p) i)<g (G.column p (x p) j) := by
  by_contra! N
  apply L.not_ge
  rw [G.solution_columns X i,G.solution_columns X j,F,H]
  apply sSup_le
  rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
  exact (N p).trans (le_sSup ⟨_,⟨p,rfl⟩,rfl⟩)

/-- The single-seed test is exact, including a common strict
cap bound. No need to quantify over all tuples again. -/
theorem strict_column_iff (i j : I) (f g : α→α)
    (F : SupPreserving f) (H : SupPreserving g) (cap : α) :
    (∃ x,G.Solves x ∧ (∀ i,x i<cap) ∧ f (x i)<g (x j)) ↔
      ∃ p t,(∀ i,G.column p t i<cap) ∧ f (G.column p t i)<g (G.column p t j) := by
  constructor
  · rintro ⟨x,X,U,L⟩
    obtain ⟨p,P⟩:=G.strict_column X F H L
    exact ⟨p,x p,fun k=>(G.column_le X le_rfl k).trans_lt (U k),P⟩
  · rintro ⟨p,t,U,L⟩
    exact ⟨G.column p t,G.column_solves p t,U,L⟩

end Graph
#print axioms adjoint_sup
#print axioms Graph.column_solves
#print axioms Graph.strict_column
#print axioms Graph.strict_column_iff
end LogicUnity.CrossRepo.DotRecoverFullWeakPaths
