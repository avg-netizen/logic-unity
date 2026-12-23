import LogicUnity.CrossRepo.DotRecoverFullOneSeedPaths
import LogicUnity.CrossRepo.DotRecoverFullStrictSuperposition

namespace LogicUnity.CrossRepo.DotRecoverFullWeakComparisonTransfer
open Function DotRecoverFullOreAge DotRecoverFullThresholdMonoid DotRecoverFullGapQuotient
open DotRecoverFullLowerAction DotRecoverFullBoundedPaths DotRecoverFullOneSeedPaths
open DotRecoverFullStrictSuperposition
variable {K I : Type} {α β : Type*} [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
variable (one : K)

def toCode : Ref K→K
  | .id => one
  | .act a => a

theorem run_code (S : ClosedAction K α) (Id : S.act.act one=id) (r : Ref K) (x : α) :
    r.run S.lower.act.act x=S.lower.act.act (toCode one r) x := by
  cases r with
  | id => exact (lower_id Id x).symm
  | act a => rfl

def spec (W : List (Comparison K I)) : Spec K I where
  Edge i j := {e : Comparison K I // e∈W ∧ e.i=i ∧ e.j=j}
  a e := toCode one e.val.right
  b e := toCode one e.val.left

theorem graph_weak (S : ClosedAction K α) (Id : S.act.act one=id)
    (W : List (Comparison K I)) (x : I→α) :
    (graph (spec one W) S).Solves x↔∀ e∈W,Weak S.lower.act.act x e := by
  constructor
  · intro H e E
    have L := H e.i e.j ⟨e,E,rfl,rfl⟩
    unfold Weak
    rw [run_code one S Id,run_code one S Id]
    exact (pull_iff S.lower.act _ _ _ _).mp L
  · intro H i j e
    have L := H e.val e.prop.1
    unfold Weak at L
    rw [run_code one S Id,run_code one S Id,e.prop.2.1,e.prop.2.2] at L
    exact (pull_iff S.lower.act _ _ _ _).mpr L

variable (S : ClosedAction K α) (T : ClosedAction K β)
variable (IdS : S.act.act one=id) (IdT : T.act.act one=id)
variable (Comp : S.comp=T.comp) (App : S.act.app=T.act.app)
variable (N : ℕ→α) (M : ℕ→β) (index : K→ℕ→ℕ)

include one IdS IdT Comp App in
/-- Every weak network with a single strict comparison transfers
once one-point anchored threshold profiles transfer for the
source points. The proof finds one seed, normalizes every path
to one compiler threshold pair, and reconstructs the target
column. There is no multituple matching hypothesis. -/
theorem weak_strict_transfer [Countable K] (W : List (Comparison K I))
    (e : Comparison K I) (x : I→α)
    (X : ∀ w∈W,Weak S.lower.act.act x w)
    (E : Strict S.lower.act.act x e)
    (B : ∃ n,∀ i,x i≤N n)
    (Profiles : ∀ i,∃ y : β,SeedProfile S T (x i) y N M index) :
    ∃ y : I→β,(∀ w∈W,Weak T.lower.act.act y w) ∧ Strict T.lower.act.act y e := by
  classical
  let G := spec one W
  have Solve : (graph G S).Solves x := (graph_weak one S IdS W x).mpr X
  let a := toCode one e.left
  let b := toCode one e.right
  have L : S.lower.act.act a (x e.i)<S.lower.act.act b (x e.j) := by
    unfold Strict at E
    rwa [run_code one S IdS,run_code one S IdS] at E
  have F : ∀ x y,S.lower.act.act a x≤y↔x≤pre S.act a y := lower_iff S.act a
  have H : ∀ x y,S.lower.act.act b x≤y↔x≤pre S.act b y := lower_iff S.act b
  obtain ⟨p,P⟩:=(graph G S).strict_own Solve F H L
  obtain ⟨n,B⟩:=B
  have Bound (j : I) (l : (graph G S).Path p j) :
      (graph G S).walk (x p) l≤N n :=
    ((graph G S).walk_le Solve le_rfl l).trans (B j)
  obtain ⟨s,Profile⟩:=Profiles p
  obtain ⟨y,Y,Q⟩:=single_column_transfer S T G one IdS IdT Comp App Profile p n Bound e.i e.j a b P
  refine ⟨y,(graph_weak one T IdT W y).mp Y,?_⟩
  unfold Strict
  rw [run_code one T IdT,run_code one T IdT]
  exact Q

#print axioms graph_weak
#print axioms weak_strict_transfer
end LogicUnity.CrossRepo.DotRecoverFullWeakComparisonTransfer
