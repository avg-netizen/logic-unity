import Mathlib.Order.Monotone.Basic
import Mathlib.Data.List.Basic
namespace LogicUnity.CrossRepo.DotRecoverFullStrictSuperposition
open Function
variable {K I α : Type*} [LinearOrder α]

/-- The identity and the actual code maps are the only
functions on points used by a signed observation. -/
inductive Ref (K : Type*) where
  | id
  | act (k : K)

def Ref.run (f : K→α→α) : Ref K→α→α
  | .id => fun x=>x
  | .act k => f k

structure Comparison (K I : Type*) where
  left : Ref K
  i : I
  right : Ref K
  j : I

def Weak (f : K→α→α) (x : I→α) (e : Comparison K I) : Prop :=
  e.left.run f (x e.i)≤e.right.run f (x e.j)

def Strict (f : K→α→α) (x : I→α) (e : Comparison K I) : Prop :=
  e.left.run f (x e.i)<e.right.run f (x e.j)

/-- A binary operation preserved by all actual maps and
strictly increasing in each variable separately. It need not
be a lexicographic injection or have a fixed radix base. -/
structure Pairing (f : K→α→α) where
  pair : α→α→α
  left : ∀ b,StrictMono (fun a=>pair a b)
  right : ∀ a,StrictMono (pair a)
  image : ∀ k a b,f k (pair a b)=pair (f k a) (f k b)

namespace Pairing
variable {f : K→α→α} (P : Pairing f)
def merge (x y : I→α) : I→α := fun i=>P.pair (x i) (y i)

theorem run_merge (r : Ref K) (x y : I→α) (i : I) :
    r.run f (P.merge x y i)=P.pair (r.run f (x i)) (r.run f (y i)) := by
  cases r with
  | id => rfl
  | act k => exact P.image k _ _

theorem weak_merge {x y : I→α} {e : Comparison K I}
    (X : Weak f x e) (Y : Weak f y e) : Weak f (P.merge x y) e := by
  unfold Weak at *
  rw [P.run_merge,P.run_merge]
  exact ((P.left _).monotone X).trans ((P.right _).monotone Y)

theorem strict_merge_left {x y : I→α} {e : Comparison K I}
    (X : Strict f x e) (Y : Weak f y e) : Strict f (P.merge x y) e := by
  unfold Strict Weak at *
  rw [P.run_merge,P.run_merge]
  exact ((P.left _) X).trans_le ((P.right _).monotone Y)

theorem strict_merge_right {x y : I→α} {e : Comparison K I}
    (X : Weak f x e) (Y : Strict f y e) : Strict f (P.merge x y) e := by
  unfold Strict Weak at *
  rw [P.run_merge,P.run_merge]
  exact ((P.left _).monotone X).trans_lt ((P.right _) Y)

include P in
/-- Finite strict constraints can be realized SEPARATELY.
If all strict constraints are contained in the common weak
system, strict monotone superposition realizes them all at once.
This includes equality as two weak inequalities, and negative
graph facts via their selected strict orientation. -/
theorem superpose (W L : List (Comparison K I)) (Sub : ∀ e∈L,e∈W)
    (Base : ∃ x,∀ e∈W,Weak f x e)
    (H : ∀ e∈L,∃ x,(∀ d∈W,Weak f x d) ∧ Strict f x e) :
    ∃ x,(∀ e∈W,Weak f x e) ∧ ∀ e∈L,Strict f x e := by
  induction L with
  | nil =>
    obtain ⟨x,X⟩:=Base
    exact ⟨x,X,by simp⟩
  | cons e l IH =>
    obtain ⟨x,X,S⟩:=IH (fun d D=>Sub d (List.mem_cons_of_mem _ D)) (fun d D=>H d (List.mem_cons_of_mem _ D))
    obtain ⟨y,Y,T⟩:=H e (by simp)
    refine ⟨P.merge x y,fun d D=>P.weak_merge (X d D) (Y d D),?_⟩
    intro d D
    rcases List.mem_cons.mp D with rfl|D
    · exact P.strict_merge_right (X d (Sub d (by simp))) T
    · exact P.strict_merge_left (S d D) (Y d (Sub d (List.mem_cons_of_mem _ D)))

include P in
/-- Exact reduction of full simultaneous satisfiability of a
finite signed pattern to separate single-strict witnesses
under its common weak system. -/
theorem superpose_iff (W L : List (Comparison K I)) (Sub : ∀ e∈L,e∈W)
    (Base : ∃ x,∀ e∈W,Weak f x e) :
    (∃ x,(∀ e∈W,Weak f x e) ∧ ∀ e∈L,Strict f x e) ↔
      (∀ e∈L,∃ x,(∀ d∈W,Weak f x d) ∧ Strict f x e) :=
  ⟨fun ⟨x,X,L⟩ e E=>⟨x,X,L e E⟩,P.superpose W L Sub Base⟩

#print axioms weak_merge
#print axioms strict_merge_left
#print axioms strict_merge_right
#print axioms superpose_iff
end Pairing
end LogicUnity.CrossRepo.DotRecoverFullStrictSuperposition
