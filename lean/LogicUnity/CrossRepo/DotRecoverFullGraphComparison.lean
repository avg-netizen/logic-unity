import LogicUnity.CrossRepo.DotRecoverFullComparisonAge
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
namespace LogicUnity.CrossRepo.DotRecoverFullGraphComparison
open Function DotRecoverFullStrictSuperposition DotRecoverFullComparisonAge
variable {K I : Type} [FI : Finite I] {α β : Type*} [LinearOrder α] [LinearOrder β]
variable (f : K→α→α) (g : K→β→β)

def Ref.code : Ref K→Option K
  | .id => none
  | .act k => some k
def codes (V : List (Comparison K I)) : List K :=
  V.flatMap (fun e=>[Ref.code e.left,Ref.code e.right].filterMap id)
theorem left_mem (V : List (Comparison K I)) {e : Comparison K I} (E : e∈V) {k : K}
    (H : e.left=.act k) : k∈codes V := by
  apply List.mem_flatMap.mpr
  exact ⟨e,E,by simp [H,Ref.code]⟩
theorem right_mem (V : List (Comparison K I)) {e : Comparison K I} (E : e∈V) {k : K}
    (H : e.right=.act k) : k∈codes V := by
  apply List.mem_flatMap.mpr
  exact ⟨e,E,by simp [H,Ref.code]⟩

/-- Compare actual outputs by treating them as extra vertices
in an unlabelled signed graph. Finite graph-age inclusion
implies finite comparison-age inclusion. -/
def GraphAgeTransfer : Prop :=
  ∀ (J : Type) [Finite J] (W : List K) (x : J→α),∃ y : J→β,
    (∀ i j,x i<x j↔y i<y j) ∧
    ∀ w∈W,∀ i j,f w (x i)=x j↔g w (y i)=y j

include FI in
theorem comparison_transfer (H : GraphAgeTransfer f g) (V : List (Comparison K I)) (x : I→α) :
    ∃ y : I→β,AllComparisons f g V x y := by
  classical
  let W := codes V
  let C := {k : K // k∈W}
  letI : Finite C := Set.Finite.to_subtype (List.finite_toSet W)
  letI : Fintype I := Fintype.ofFinite I
  letI : Fintype C := Fintype.ofFinite C
  let J := I×Option C
  letI : Fintype J := inferInstanceAs (Fintype (I×Option C))
  letI : Finite J := Fintype.finite inferInstance
  let t : J→α := fun p=>match p.2 with
    | none => x p.1
    | some k => f k.val (x p.1)
  obtain ⟨u,O,G⟩:=H J W t
  let y : I→β := fun i=>u (i,none)
  have act_eq (k : C) (i : I) : g k.val (y i)=u (i,some k) :=
    (G k.val k.prop (i,none) (i,some k)).mp rfl
  have compare (r s : Ref K) (i j : I)
      (R : ∀ k,r=.act k→k∈W) (S : ∀ k,s=.act k→k∈W) :
      r.run f (x i)<s.run f (x j)↔r.run g (y i)<s.run g (y j) := by
    cases r with
    | id =>
      cases s with
      | id => exact O (i,none) (j,none)
      | act b =>
        let b' : C := ⟨b,S b rfl⟩
        change t (i,none)<t (j,some b')↔y i<g b (y j)
        rw [act_eq b' j]
        exact O (i,none) (j,some b')
    | act a =>
      let a' : C := ⟨a,R a rfl⟩
      cases s with
      | id =>
        change t (i,some a')<t (j,none)↔g a (y i)<y j
        rw [act_eq a' i]
        exact O (i,some a') (j,none)
      | act b =>
        let b' : C := ⟨b,S b rfl⟩
        change t (i,some a')<t (j,some b')↔g a (y i)<g b (y j)
        rw [act_eq a' i,act_eq b' j]
        exact O (i,some a') (j,some b')
  refine ⟨y,?_ ,?_⟩
  · intro e E
    exact not_lt.symm.trans ((not_congr (compare e.right e.left e.j e.i (fun k=>right_mem V E) (fun k=>left_mem V E))).trans not_lt)
  · intro e E
    exact compare e.left e.right e.i e.j (fun k=>left_mem V E) (fun k=>right_mem V E)

include FI in
theorem weak_strict_transfer (H : GraphAgeTransfer f g) (W : List (Comparison K I)) (e : Comparison K I)
    (X : ∃ x, (∀ w∈W,Weak f x w) ∧ Strict f x e) :
    ∃ y,(∀ w∈W,Weak g y w)∧Strict g y e := by
  obtain ⟨x,S,L⟩:=X
  obtain ⟨y,Y⟩:=comparison_transfer f g H (e::W) x
  exact ⟨y,fun w M=>(Y.1 w (List.mem_cons_of_mem _ M)).mp (S w M),(Y.2 e (by simp)).mp L⟩

#print axioms comparison_transfer
#print axioms weak_strict_transfer
end LogicUnity.CrossRepo.DotRecoverFullGraphComparison
