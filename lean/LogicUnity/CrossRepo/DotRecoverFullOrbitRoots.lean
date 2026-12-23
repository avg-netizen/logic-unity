import LogicUnity.CrossRepo.DotRecoverFullOreClosure
import Mathlib.Order.WellFounded
namespace LogicUnity.CrossRepo.DotRecoverFullOrbitRoots
open Function DotRecoverFullOreAge DotRecoverFullOreClosure
variable {K α : Type*} [LinearOrder α] (A : Action K α)
variable [Nonempty K]
variable (comp : K→K→K)
variable (C : ∀ a b x,A.act (comp a b) x=A.act a (A.act b x))

/-- Points are connected when some code image of each is equal.
The braid law, not a right cancellation assumption, makes this
relation transitive. -/
def Connected (x y : α) : Prop := ∃ a b,A.act a x=A.act b y

theorem connected_refl (x : α) : Connected A x x :=
  ⟨Classical.choice inferInstance,Classical.choice inferInstance,rfl⟩

theorem connected_symm {x y : α} (H : Connected A x y) : Connected A y x := by
  obtain ⟨a,b,E⟩:=H
  exact ⟨b,a,E.symm⟩

include comp C in
theorem connected_trans {x y z : α} (H : Connected A x y) (L : Connected A y z) :
    Connected A x z := by
  obtain ⟨a,b,E⟩:=H
  obtain ⟨c,d,F⟩:=L
  refine ⟨comp (A.app b c) a,comp b d,?_⟩
  rw [C,C,E,A.braid,F]

include comp C in
theorem connected_action (a : K) (x : α) : Connected A x (A.act a x) :=
  ⟨comp a a,a,by rw [C]⟩

/-- Every connected component has a canonical least orbit
representative, because actual rank ordinal domains are
well-ordered. This root is stronger than mere absence of
preimages: no smaller point can share a future image. -/
def Root (r : α) : Prop := ∀ x,Connected A x r → r ≤ x

variable [WellFoundedLT α]

include comp C in
theorem root_exists (x : α) : ∃ r,Root A r∧Connected A r x := by
  let S : Set α := {r | Connected A r x}
  have N : S.Nonempty := ⟨x,connected_refl A x⟩
  let r := WellFounded.min wellFounded_lt S N
  have R : r∈S := WellFounded.min_mem wellFounded_lt S N
  refine ⟨r,fun y H=>le_of_not_gt (fun L=>?_ ),R⟩
  have Y : y∈S := connected_trans A comp C H R
  exact WellFounded.not_lt_min wellFounded_lt S Y L

theorem root_unique {r s : α} (R : Root A r) (S : Root A s)
    (H : Connected A r s) : r=s :=
  le_antisymm (R _ (connected_symm A H)) (S _ H)

include comp C in
theorem root_no_moving_preimage {r : α} (R : Root A r) (a : K) {x : α}
    (E : A.act a x=r) : ¬x<r := by
  intro L
  have H := connected_action A comp C a x
  rw [E] at H
  exact L.not_ge (R x H)

include comp C in
theorem root_eq_range_at_fixed {r : α} (R : Root A r) (a : K) :
    r∈Set.range (A.act a)↔A.act a r=r := by
  constructor
  · rintro ⟨x,E⟩
    have L : r≤x := le_of_not_gt (root_no_moving_preimage A comp C R a E)
    have M : x≤r := E ▸ (A.strict a).le_apply
    subst r
    have X : x=A.act a x := le_antisymm M L
    exact congrArg (A.act a) X.symm
  · intro E
    exact ⟨r,E⟩

include comp C in
/-- On an orbit root, the generator/self-application equality
has no hidden range witness: it is exactly the fixed-point
condition. This holds for every actual code at every root. -/
theorem root_equalizer {r : α} (R : Root A r) (a : K) :
    A.act a r=A.act (A.app a a) r↔A.act a r=r :=
  (A.range_eq a r).symm.trans (root_eq_range_at_fixed A comp C R a)

variable {β : Type*} [LinearOrder β] (B : Action K β)
variable (Apps : A.app=B.app)
variable (CB : ∀ a b x,B.act (comp a b) x=B.act a (B.act b x))

/-- A finite family of root forward-orbits can serve as a shared
subaction using its code-indexed orbit charts. They do not need
to be disjoint or injectively labelled. -/
def ForwardOrder {ι : Type*} (r : ι→α) (s : ι→β) : Prop :=
  ∀ i j a b,A.act a (r i)<A.act b (r j)↔B.act a (s i)<B.act b (s j)

include comp C Apps CB in
def rootShared {ι : Type*} (r : ι→α) (s : ι→β)
    (H : ForwardOrder A B r s) : Shared A B (ι×K) where
  map a p := (p.1,comp a p.2)
  left p := A.act p.2 (r p.1)
  right p := B.act p.2 (s p.1)
  order p q := H p.1 q.1 p.2 q.2
  left_act a p := (C a p.2 (r p.1)).symm
  right_act a p := (CB a p.2 (s p.1)).symm
  apps := Apps

include comp C Apps CB in
/-- This is a genuine reduction of full RECOVER: it is enough to
transfer forward-order profiles of finite families of least
connected representatives. Arbitrary points and arbitrary
preimages then follow from the exact localization theorem. -/
theorem full_transfer_of_roots {ι : Type*} (x : ι→α)
    (H : ∀ r : ι→α,(∀ i,Root A (r i))→∃ s : ι→β,ForwardOrder A B r s) :
    ∃ y : ι→β,(∀ i j,x i<x j↔y i<y j) ∧
      ∀ a i j,A.act a (x i)=x j↔B.act a (y i)=y j := by
  classical
  choose r R E using fun i=>root_exists A comp C (x i)
  obtain ⟨s,S⟩:=H r R
  let M := rootShared A comp C B Apps CB r s S
  have L (i : ι) : ∃ a m,A.act a (x i)=M.left m := by
    obtain ⟨a,b,H⟩:=E i
    exact ⟨b,(i,a),H.symm⟩
  obtain ⟨y,_,O,G⟩:=M.localization_transfer x L
  exact ⟨y,O,G⟩

#print axioms connected_trans
#print axioms root_exists
#print axioms root_eq_range_at_fixed
#print axioms root_equalizer
#print axioms full_transfer_of_roots
end LogicUnity.CrossRepo.DotRecoverFullOrbitRoots
