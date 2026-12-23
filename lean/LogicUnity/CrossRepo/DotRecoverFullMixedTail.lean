import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Monotone.Basic

namespace LogicUnity.CrossRepo.DotRecoverFullMixedTail
open Function

/-- Syntax of the two Laver operations. The result only needs
compatibility of their actions on the underlying points. -/
inductive Expr where
  | gen
  | comp (a b : Expr)
  | app (a b : Expr)

namespace Expr
def shift : Expr→ℕ
  | gen => 1
  | comp a b => shift a+shift b
  | app _ b => shift b

def depth : Expr→ℕ
  | gen => 0
  | comp a b => max a.depth b.depth
  | app a b => a.shift+max a.depth b.depth

def leaves : Expr→ℕ
  | gen => 1
  | comp a b => a.leaves+b.leaves
  | app a b => a.leaves+b.leaves

theorem shift_pos (w : Expr) : 0<w.shift := by
  induction w with
  | gen => decide
  | comp a b A B => change 0<a.shift+b.shift;omega
  | app a b A B => exact B

theorem depth_shift_le (w : Expr) : w.depth+w.shift≤w.leaves := by
  induction w with
  | gen => decide
  | comp a b A B =>
    change max a.depth b.depth+(a.shift+b.shift)≤a.leaves+b.leaves
    omega
  | app a b A B =>
    change a.shift+max a.depth b.depth+b.shift≤a.leaves+b.leaves
    omega
end Expr

/-- Evaluation of arbitrary mixed compiler words. The crucial
application axiom is exactly the intertwining identity of
embedding algebras, with no table or rank hypothesis. -/
structure Model (α : Type*) where
  f : α→α
  eval : Expr→α→α
  gen : eval .gen=f
  comp : ∀ a b x,eval (.comp a b) x=eval a (eval b x)
  app : ∀ a b x,eval (.app a b) (eval a x)=eval a (eval b x)

namespace Model
variable {α : Type*} (M : Model α)

/-- Every mixed word acts as an eventual positive power of the
generator on the successive images of that generator. Both
threshold and displacement are determined solely by syntax. -/
theorem eventual (w : Expr) : ∀ n≥w.depth,∀ x,M.eval w (M.f^[n] x)=M.f^[n+w.shift] x := by
  induction w with
  | gen =>
    intro n _ x
    rw [M.gen]
    change M.f (M.f^[n] x)=M.f^[n+1] x
    exact (Function.iterate_succ_apply' M.f n x).symm
  | comp a b A B =>
    intro n H x
    have Ha : a.depth≤n := (le_max_left ..).trans H
    have Hb : b.depth≤n := (le_max_right ..).trans H
    rw [M.comp,B n Hb,A (n+b.shift) (Ha.trans (Nat.le_add_right ..))]
    rw [show (Expr.comp a b).shift=a.shift+b.shift from rfl,show n+b.shift+a.shift=n+(a.shift+b.shift) by omega]
  | app a b A B =>
    intro n H x
    let m := n-a.shift
    have E : n=m+a.shift := by change a.shift+max a.depth b.depth≤n at H;dsimp [m];omega
    have Ha : a.depth≤m := by change a.shift+max a.depth b.depth≤n at H;dsimp [m];omega
    have Hb : b.depth≤m := by change a.shift+max a.depth b.depth≤n at H;dsimp [m];omega
    rw [show n=m+a.shift from E,←A m Ha,M.app,B m Hb,A (m+b.shift) (Ha.trans (Nat.le_add_right ..))]
    rw [show (Expr.app a b).shift=b.shift from rfl,show m+b.shift+a.shift=m+a.shift+b.shift by omega]

/-- On a sufficiently deep common image, a mixed-word graph
edge is exactly a power edge on the preimages. This includes
negative edges, since it is an iff. -/
theorem tail_edge (F : Injective M.f) (w : Expr) {n : ℕ} (H : w.depth≤n)
    (a b : α) : M.eval w (M.f^[n] a)=M.f^[n] b ↔ M.f^[w.shift] a=b := by
  rw [M.eventual w n H,Function.iterate_add_apply]
  exact (F.iterate n).eq_iff

/-- Exact transfer of arbitrary finite or infinite sets of mixed
codes with bounded syntactic threshold, on tuples in a common
power image. The source and target models can differ. -/
theorem tail_transfer {β ι : Type*} [LinearOrder α] [LinearOrder β]
    (N : Model β) (F : StrictMono M.f) (G : StrictMono N.f)
    (s : ι→α) (t : ι→β) (n : ℕ) (W : Set Expr)
    (B : ∀ w∈W,w.depth≤n)
    (Ord : ∀ i j,s i<s j↔t i<t j)
    (Edges : ∀ k : ℕ,∀ i j,M.f^[k] (s i)=s j↔N.f^[k] (t i)=t j) :
    (∀ i j,M.f^[n] (s i)<M.f^[n] (s j)↔N.f^[n] (t i)<N.f^[n] (t j)) ∧
    ∀ w∈W,∀ i j,M.eval w (M.f^[n] (s i))=M.f^[n] (s j) ↔
      N.eval w (N.f^[n] (t i))=N.f^[n] (t j) := by
  refine ⟨fun i j=>(F.iterate n).lt_iff_lt.trans ((Ord i j).trans (G.iterate n).lt_iff_lt.symm),?_⟩
  intro w Hw i j
  rw [M.tail_edge F.injective w (B w Hw),N.tail_edge G.injective w (B w Hw)]
  exact Edges _ i j

/-- A one-point signed pattern already distinguishes the outside
of the first image from its inside: gen and self-application
agree at every point in image f. -/
theorem first_image_agree (x : α) : M.eval .gen (M.f x)=M.eval (.app .gen .gen) (M.f x) := by
  rw [←M.gen,M.app]

#print axioms Expr.depth_shift_le
#print axioms eventual
#print axioms tail_edge
#print axioms tail_transfer
#print axioms first_image_agree
end Model
end LogicUnity.CrossRepo.DotRecoverFullMixedTail
