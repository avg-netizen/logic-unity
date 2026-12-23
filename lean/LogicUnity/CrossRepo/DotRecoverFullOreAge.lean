import Mathlib.Order.Monotone.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Set.Function

namespace LogicUnity.CrossRepo.DotRecoverFullOreAge
open Function

/-- Only the ordinal action of application is needed. The
equalizer/range law is a genuine extra fact of elementary rank
embeddings, and is separated here from abstract Laver laws. -/
structure Action (K α : Type*) [LinearOrder α] where
  act : K→α→α
  app : K→K→K
  strict : ∀ k,StrictMono (act k)
  braid : ∀ a b x,act (app a b) (act a x)=act a (act b x)
  range_eq : ∀ a x,x∈Set.range (act a) ↔ act a x=act (app a a) x

/-- A shared subaction may have arbitrary size; we do not assume
that its points are literal ordinals or even that its indexing
map is injective. Its order and action observations coincide. -/
structure Shared {K α β : Type*} [LinearOrder α] [LinearOrder β]
    (A : Action K α) (B : Action K β) (M : Type*) where
  map : K→M→M
  left : M→α
  right : M→β
  order : ∀ m n,left m<left n↔right m<right n
  left_act : ∀ a m,A.act a (left m)=left (map a m)
  right_act : ∀ a m,B.act a (right m)=right (map a m)
  apps : A.app=B.app

namespace Shared
variable {K α β M : Type*} [LinearOrder α] [LinearOrder β]
variable {A : Action K α} {B : Action K β} (S : Shared A B M)

theorem eq (m n : M) : S.left m=S.left n↔S.right m=S.right n := by
  have L := S.order m n
  have R := S.order n m
  constructor
  · intro E
    exact le_antisymm (le_of_not_gt (fun H=>(R.mpr H).ne E.symm))
      (le_of_not_gt (fun H=>(L.mpr H).ne E))
  · intro E
    exact le_antisymm (le_of_not_gt (fun H=>(R.mp H).ne E.symm))
      (le_of_not_gt (fun H=>(L.mp H).ne E))

/-- A shared point belongs to the range of a code in one
realization exactly when it does in the other. This uses the
nontrivial actual equalizer/range law. -/
theorem range_iff (a : K) (m : M) : S.left m∈Set.range (A.act a) ↔
    S.right m∈Set.range (B.act a) := by
  rw [A.range_eq,B.range_eq,S.left_act,S.left_act,S.right_act,S.right_act,←S.apps,S.eq]

/-- Fractions of shared points: these are genuine points which a
code sends into the shared subaction. -/
def Fraction : Type _ := {p : K×M // S.left p.2∈Set.range (A.act p.1)}

noncomputable def leftFrac (p : S.Fraction) : α := Classical.choose p.prop

noncomputable def rightFrac (p : S.Fraction) : β :=
  Classical.choose ((S.range_iff p.val.1 p.val.2).mp p.prop)

theorem leftFrac_ok (p : S.Fraction) : A.act p.val.1 (S.leftFrac p)=S.left p.val.2 :=
  Classical.choose_spec p.prop

theorem rightFrac_ok (p : S.Fraction) : B.act p.val.1 (S.rightFrac p)=S.right p.val.2 :=
  Classical.choose_spec ((S.range_iff p.val.1 p.val.2).mp p.prop)

/-- The braid identity furnishes an exact common left
denominator for any pair of fractions. Their comparison depends
ONLY on the two numerators in the shared subaction. -/
theorem frac_left_compare (p q : S.Fraction) :
    S.leftFrac p<S.leftFrac q ↔ S.left (S.map (A.app p.val.1 q.val.1) p.val.2)<
      S.left (S.map p.val.1 q.val.2) := by
  rw [←S.left_act,←S.left_act,←S.leftFrac_ok,←S.leftFrac_ok,A.braid]
  exact (((A.strict p.val.1).comp (A.strict q.val.1)).lt_iff_lt).symm

theorem frac_right_compare (p q : S.Fraction) :
    S.rightFrac p<S.rightFrac q ↔ S.right (S.map (A.app p.val.1 q.val.1) p.val.2)<
      S.right (S.map p.val.1 q.val.2) := by
  rw [S.apps,←S.right_act,←S.right_act,←S.rightFrac_ok,←S.rightFrac_ok,B.braid]
  exact (((B.strict p.val.1).comp (B.strict q.val.1)).lt_iff_lt).symm

theorem frac_order (p q : S.Fraction) :
    S.leftFrac p<S.leftFrac q↔S.rightFrac p<S.rightFrac q :=
  (S.frac_left_compare p q).trans
    ((S.order _ _).trans (S.frac_right_compare p q).symm)

theorem frac_eq (p q : S.Fraction) :
    S.leftFrac p=S.leftFrac q↔S.rightFrac p=S.rightFrac q := by
  constructor
  · intro E
    exact le_antisymm (le_of_not_gt (fun H=>((S.frac_order q p).mpr H).ne E.symm))
      (le_of_not_gt (fun H=>(S.frac_order p q).mpr H |>.ne E))
  · intro E
    exact le_antisymm (le_of_not_gt (fun H=>((S.frac_order q p).mp H).ne E.symm))
      (le_of_not_gt (fun H=>(S.frac_order p q).mp H |>.ne E))

/-- Every code acts on fractions by application on the
denominator and the shared action on the numerator. -/
def actFraction (a : K) (p : S.Fraction) : S.Fraction :=
  ⟨(A.app a p.val.1,S.map a p.val.2),⟨A.act a (S.leftFrac p),by
    rw [A.braid,S.leftFrac_ok,S.left_act]⟩⟩

theorem act_leftFrac (a : K) (p : S.Fraction) :
    S.leftFrac (S.actFraction a p)=A.act a (S.leftFrac p) := by
  apply (A.strict (A.app a p.val.1)).injective
  rw [A.braid,S.leftFrac_ok,S.left_act]
  exact S.leftFrac_ok (S.actFraction a p)

theorem act_rightFrac (a : K) (p : S.Fraction) :
    S.rightFrac (S.actFraction a p)=B.act a (S.rightFrac p) := by
  apply (B.strict (B.app a p.val.1)).injective
  rw [B.braid,S.rightFrac_ok,S.right_act]
  simpa only [actFraction,S.apps] using S.rightFrac_ok (S.actFraction a p)

theorem frac_graph (a : K) (p q : S.Fraction) :
    A.act a (S.leftFrac p)=S.leftFrac q ↔ B.act a (S.rightFrac p)=S.rightFrac q := by
  rw [←S.act_leftFrac,←S.act_rightFrac,S.frac_eq]

/-- The inverse-closed enrichment of the common subaction has
identical complete signed observations, across arbitrary tuple
sizes and all codes at once. No finite case enumeration. -/
theorem localization_transfer {ι : Type*} (x : ι→α)
    (H : ∀ i,∃ a m,A.act a (x i)=S.left m) :
    ∃ y : ι→β,
      (∀ i,∃ a m,B.act a (y i)=S.right m) ∧
      (∀ i j,x i<x j↔y i<y j) ∧
      ∀ a i j,A.act a (x i)=x j↔B.act a (y i)=y j := by
  classical
  choose a m E using H
  let p (i : ι) : S.Fraction := ⟨(a i,m i),⟨x i,E i⟩⟩
  have L (i : ι) : S.leftFrac (p i)=x i :=
    (A.strict (a i)).injective ((S.leftFrac_ok (p i)).trans (E i).symm)
  refine ⟨fun i=>S.rightFrac (p i),fun i=>⟨a i,m i,S.rightFrac_ok (p i)⟩,?_ ,?_⟩
  · intro i j
    simpa only [L] using S.frac_order (p i) (p j)
  · intro k i j
    simpa only [L] using S.frac_graph k (p i) (p j)

#print axioms range_iff
#print axioms frac_order
#print axioms frac_graph
#print axioms localization_transfer
end Shared
end LogicUnity.CrossRepo.DotRecoverFullOreAge
