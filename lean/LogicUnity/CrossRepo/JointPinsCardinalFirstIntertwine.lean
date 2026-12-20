import LogicUnity.CrossRepo.JointPinsCardinalFirstChoice

/-!
# Equivariant left inverses at the full cut bound

On any prescribed set smaller than the first gap cofinality there
is an increasing left inverse of P that intertwines Q with the
ordinary first shift. The inverse is exact everywhere on the range.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace First
variable {H F G K : Set (IterUlt M)} {z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))
local notation "R" => up M

namespace Axis
variable (v : Axis p q)
local notation "P" => shift M p v.mono
local notation "Q" => shift M q v.inc

variable {x y t d : F} {f : F → IterUlt M}


include v in
theorem recursion (a : Small F) : ∃ f : F → I, ∀ x : F, v.Step x (fun t _ => f t) (f x) := by
  classical
  let g (x : F) (k : ∀ y : F, y < x → I) : I :=
    if h : ∃ z, v.Step x k z then h.choose else x.val
  let f : F → I := wellFounded_lt.fix g
  have e (x : F) : f x = g x (fun y _ => f y) := wellFounded_lt.fix_eq _ _
  refine ⟨f,?_⟩
  intro x
  apply WellFounded.induction wellFounded_lt x
  intro y ih
  have b := v.choose a (show v.Prior y f from fun z l => ih z l)
  conv_rhs => rw [e y]
  simp only [g,dif_pos b]
  exact b.choose_spec

theorem inter (h : ∀ x : F, v.Step x (fun t _ => f t) (f x))
    (e : y.val = Q x.val) : f y = R (f x) := by
  by_cases b : x.val ∈ Set.range P
  · obtain ⟨z,l⟩ := b
    rw [(h x).exact _ l]
    exact (h y).exact _ (by rw [←v.commute,l,←e])
  exact (h y).under x ((v.moves (v.above b).le).trans_eq e.symm) e

theorem inverse (a : Small F) :
    ∃ g : I → I, Function.LeftInverse g P ∧ StrictMonoOn g F ∧
      (∀ x ∈ F, g (Q x) = R (g x)) ∧ ∀ x ∈ F, P (g x) ≤ x := by
  classical
  haveI : Nonempty I := ⟨s 0⟩
  let K := F ∪ Q '' F
  obtain ⟨f,h⟩ := v.recursion (a.union (a.image Q))
  let g (x : I) := if b : x ∈ K then f ⟨x,b⟩ else Function.invFun P x
  have m (x : K) : g x.val = f x := dif_pos x.property
  have d (x : I) (l : x ∈ F) : x ∈ K := Or.inl l
  refine ⟨g,?_,?_,?_,?_⟩
  · intro x
    by_cases y : P x ∈ K
    · exact (m ⟨_,y⟩).trans ((h _).exact _ rfl)
    exact (dif_neg y).trans (Function.leftInverse_invFun
      (shift_strictMono M _ v.mono).injective x)
  · intro x l y u r
    rw [m ⟨_,d _ l⟩,m ⟨_,d _ u⟩]
    exact (h _).strict _ r
  · intro x l
    let u : K := ⟨Q x,.inr ⟨_,l,rfl⟩⟩
    exact (m u).trans ((v.inter h (x:=⟨_,d _ l⟩) (y:=u) rfl).trans
      (congrArg R (m ⟨_,d _ l⟩).symm))
  intro x l
  rw [m ⟨_,d _ l⟩]
  exact (h _).bound

end Axis
end First
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.recursion
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.inter
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.inverse
