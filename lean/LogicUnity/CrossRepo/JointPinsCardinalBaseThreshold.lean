import LogicUnity.CrossRepo.JointPinsCardinalBaseCode

/-!
# Equality of the unrestricted signed and order thresholds

For every support smaller than the cofinality of the first gap
there is a single retraction preserving the whole signed diagram
on that support. The inverse equation holds on the entire range
of the skip, including points outside the support. The signed application
and the exact failure spectrum follow.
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
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {n i j : ℕ}

namespace Atlas
variable (A : Atlas M H)

variable {F : Set (IterUlt M)} {B : Finset (IterUlt M)}
variable {f : IterUlt M → IterUlt M}

variable {A}

namespace Code
variable (C : Code A)

def support (F : Set I) := Set.range (fun z : F × ℕ => C.labels z.1.val z.2)

theorem signed (h : StrictMonoOn f (C.support F)) : DiagramOn F (C.change f) := by
  apply from_finite
  intro B w
  refine C.finite_signed (h.mono ?_)
  intro x e
  obtain ⟨y,m,r⟩ := Finset.mem_biUnion.mp e
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp r
  exact ⟨(⟨y,w m⟩,i),rfl⟩

theorem size : #(C.support F) ≤ max ℵ₀ (#F) := by
  have l : ℵ₀ ≤ max ℵ₀ (#F) := le_max_left _ _
  refine mk_range_le.trans ?_
  rw [mk_prod,mk_nat,lift_aleph0,lift_uzero]
  exact mul_le_of_le l (le_max_right _ _) l

theorem more (v : C.Natural) (a : StrictMono p) :
    C.support (F ∪ Set.range (shift M _ a)) ⊆ C.support F ∪ Set.range (shift M _ a) := by
  rintro _ ⟨⟨⟨y,m⟩,i⟩,rfl⟩
  rcases m with m|⟨x,rfl⟩
  · exact Or.inl ⟨(⟨y,m⟩,i),rfl⟩
  exact Or.inr ⟨C.labels x i,(congrFun (v a x).2 i).symm⟩

end Code
end Atlas
variable {F : Set (IterUlt M)}

theorem inverse (b : #F < Order.cof (Set.Iio (s 1))) :
    ∃ g, Function.LeftInverse g (kShift M) ∧ DiagramOn F g := by
  obtain ⟨H,_,⟨A⟩⟩ := atlas M
  obtain ⟨C,v⟩ := Atlas.Code.natural A
  have l := (many M).trans ((threshold_bounds M).1.trans_le (threshold_bounds M).2)
  obtain ⟨g,u,_,r⟩ := order_retraction (F:=C.support F) (C.size.trans_lt (max_lt l b))
  exact ⟨C.change g,C.left v skipSecond_strict u,C.signed fun _ m _ _ j => r _ m _ j⟩

theorem signed (b : #F < Order.cof (Set.Iio (s 1))) : Signed F := by
  obtain ⟨g,h,d⟩ := inverse b
  obtain ⟨r,t,l⟩ := application_of_retraction h d
  exact ⟨r,l,t⟩

theorem canonical (M : NormalMeasure Ω) :
    threshold M = Order.cof (Set.Iio (seed (M:=M) 1)) := by
  refine le_antisymm (threshold_bounds M).2 ?_
  obtain ⟨F,e,r⟩ := (signed_exact M).1
  exact le_of_not_gt fun a => r (signed (e.trans_lt a))

theorem failures (M : NormalMeasure Ω) (c : Cardinal.{u}) :
    SignedFailure M c ↔ Order.cof (Set.Iio (seed (M:=M) 1)) ≤ c ∧ c ≤ 2 ^ #Ω := by
  rw [failure_interval,canonical]

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.Code.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.Code.size
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.Code.more
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.inverse
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.canonical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.failures
