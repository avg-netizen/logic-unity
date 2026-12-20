import LogicUnity.CrossRepo.JointPinsCardinalAnyNesting

/-!
# Changing the order of division

The two decompositions of the same triple are increasing and
onto. Rigidity yields equality. In particular each starting point
for the longer length is also a starting point for every shorter
length, at its own index.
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
variable {a b d t : IterUlt M} {k m : ℕ}

theorem nest (l : i < j) (h : a < s j) (u : b < s i) (x : I) :
    combine i (combine j x a) b = combine j x (combine i a b) := by
  let f (z : I) := combine j (first j (first i z))
    (combine i (last j (first i z)) (last i z))
  have e (x a b : I) (h : a < s j) (u : b < s i) :
      f (combine i (combine j x a) b) = combine j x (combine i a b) := by
    unfold f
    rw [head _ u,tail _ u,head _ h,tail _ h]
  have m : StrictMono f := by
    intro y z v
    obtain ⟨y,b,u,rfl⟩ := split i y
    obtain ⟨z,d,k,rfl⟩ := split i z
    obtain ⟨y,a,h,rfl⟩ := split j y
    obtain ⟨z,t,g,rfl⟩ := split j z
    rw [e y a b h u,e z t d g k]
    rcases (lex u k).mp v with p|⟨p,r⟩
    · rcases (lex h g).mp p with q|⟨rfl,w⟩
      · exact step q (closed l h (u.trans (seed_strictMono M l))) _
      exact within _ _ (step w u _)
    obtain ⟨rfl,rfl⟩ := unique h g p
    exact within _ _ (within _ _ r)
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨y,t,k,rfl⟩ := split j y
    refine ⟨combine i (combine j y (first i t)) (last i t),?_⟩
    rw [e y _ _ ((first_le _ _).trans_lt k) (small i t),recover]
  exact (rigid m onto _).symm.trans (e x a b h u)

theorem absorb (l : i < j) (x : I) :
    start i (start j x) = start j x := by
  have t := nest l (below M j) (below M i) x
  change start i (start j x) = combine j x (start i O) at t
  rw [start_zero] at t
  exact t

theorem start_bound (i : ℕ) (x y : I) : x < start i y ↔ first i x < y := by
  have a := lex (small i x) (below M i) (x:=first i x) (y:=y)
  rw [recover,or_iff_left (fun e => e.2.not_ge (least _))] at a
  exact a

end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.nest
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.absorb
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.start_bound
