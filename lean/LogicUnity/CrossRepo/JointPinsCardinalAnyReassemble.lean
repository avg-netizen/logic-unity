import LogicUnity.CrossRepo.JointPinsCardinalAnyComparison

/-!
# Restoring the elements inside each interval

The inverse on the indices intertwines the two scaled actions.
Inside each interval use a single, ordinary order inverse with no
action constraints. The two maps combine into a commuting left
inverse on the original elements.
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

namespace AnySlot
open First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


local notation "O" => zero M
variable {a d t : IterUlt M} {k m : ℕ}

namespace Comparison
variable (v : Comparison n p q r)
local notation "P" => shift M p v.mono
local notation "Q" => shift M q v.src.mono
local notation "R" => shift M r v.tgt.mono

theorem part (a : First.Small F) :
    ∃ h : I → I, Function.LeftInverse h P ∧ StrictMonoOn h (last (p n) '' F) ∧
      ∀ x ∈ F, h (last (p n) x) < s n := by
  have t := (a.image (last (p n))).insert (s (p n))
  obtain ⟨h,u,d⟩ := Families.Blocks.inverse
    (t.trans_eq (Families.Blocks.native_size M 0).symm) v.mono v.zero
  refine ⟨h,u,fun _ l _ k r => (d.order (.inr l) (.inr k)).mp r,?_⟩
  intro x m
  have y := (d.order (.inr ⟨x,m,rfl⟩) (.inl rfl)).mp (small (p n) x)
  exact y.trans_eq ((congrArg h (shift_seed M p v.mono n).symm).trans (u _))

theorem inverse (b : v.Smooth (M:=M)) (a : First.Small F) :
    ∃ f : I → I, Function.LeftInverse f P ∧ StrictMonoOn f F ∧ ∀ x ∈ F, f (Q x) = R (f x) := by
  obtain ⟨g,t,k,e,_⟩ := (v.scale b).inverse (a.image (first (p n)))
  obtain ⟨h,u,d,l⟩ := v.part a
  let f (x : I) := combine n (g (first (p n) x)) (h (last (p n) x))
  refine ⟨f,?_,?_,?_⟩
  · intro x
    unfold f
    rw [shift_first,shift_last,t _,u _,recover]
  · intro x m y j w
    have r := lex (small (p n) x) (small (p n) y) (x:=first (p n) x) (y:=first (p n) y)
    rw [recover,recover] at r
    unfold f
    rcases r.mp w with i|⟨i,z⟩
    · exact step (k ⟨x,m,rfl⟩ ⟨y,j,rfl⟩ i) (l x m) _
    rw [i]
    exact within _ _ (d ⟨x,m,rfl⟩ ⟨y,j,rfl⟩ z)
  intro x m
  have j : g (v.src.act (first (p n) x)) = v.tgt.act (g (first (p n) x)) :=
    e _ ⟨x,m,rfl⟩
  rw [v.src.recover x,v.tgt.recover (f x)]
  unfold f
  rw [head _ (small _ _),tail _ (small _ _),head _ (l x m),tail _ (l x m),j]

end Comparison
end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Comparison.part
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Comparison.inverse
