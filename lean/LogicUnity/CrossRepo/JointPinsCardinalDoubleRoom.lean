import LogicUnity.CrossRepo.JointPinsCardinalDoubleRank

/-!
# A single spacing for all blocks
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

namespace Double
open Unary
open First
variable {H F G K : Set (IterUlt M)} {x y z : IterUlt M} {p q r : ℕ → ℕ}
variable {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))



open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}
variable {a b d t : IterUlt M} {k m : ℕ}
open Full.Thin (trim)
variable {B : Columns.Tails Ω}

variable {ρ : IterUlt M → IterUlt M} {u w : IterUlt M}

namespace Label
variable {A C : Label M (IterUlt M)} {V W : Label M ℕ}

variable {T : Set (Label M (IterUlt M))}
variable (bT : #T < Order.cof (Set.Iio (seed (M:=M) 1))) (aT : ∀ a ∈ T, seed (M:=M) 0 ≤ a.low)

theorem tighten (a : Unary.Fits g x) (l : Band 0 y) (k : y ≤ x) : Unary.Fits g y :=
  ⟨l,fun i z u v => ((strict i).monotone k).trans_lt (a.2 i z u v)⟩

theorem allowance (l : s 0 ≤ A.low) (r : Band 0 (ρ A.raw)) (h : Ω → Ω) :
    ∃ y : I, Band 0 y ∧ ∀ g, Unary.Fits g y → Control g ρ A.cap A.raw ∧
      (A.high ∉ Set.range s → payload h ρ A (top A.high) < trim g A.high) := by
  have v := at_top (l.trans A.le)
  obtain ⟨f,u,_⟩ := unaryAt_cofinal_below_nextSeed M _ (payload_small v r h)
  have q : ∃ d, Band 0 d ∧ (Gap A.cap A.raw → A.raw < run A.cap 1 d) := by
    by_cases a : Gap A.cap A.raw
    · obtain ⟨d,m,k⟩ := a.bound
      exact ⟨d,m,fun _ => k⟩
    exact ⟨A.cap,A.test.band,fun h => (a h).elim⟩
  obtain ⟨d,m,k⟩ := q
  let y := max (max A.cap (ρ A.raw)) (max d (unaryAt M 0 f))
  have j : A.cap ≤ y := (le_max_left _ _).trans (le_max_left _ _)
  have b : ρ A.raw ≤ y := (le_max_right _ _).trans (le_max_left _ _)
  have e : d ≤ y := (le_max_left _ _).trans (le_max_right _ _)
  have w : unaryAt M 0 f ≤ y := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨y,⟨A.test.band.1.trans j,max_lt (max_lt A.test.band.2 r.2)
    (max_lt m.2 (unaryAt_lt_nextSeed _ _ _))⟩,fun g a =>
      ⟨⟨tighten a A.test.band j,tighten a r b,fun h => ⟨_,tighten a m e,k h⟩⟩,?_⟩⟩
  intro o
  have t := v.1.lt_of_ne (fun b => o ⟨_,b⟩)
  exact u.trans ((line_unary _ _).symm.trans_le ((Unary.strict _).monotone w) |>.trans_lt
    (a.2 _ _ v t))

include bT aT

theorem ready (B : Columns.Tails Ω) :
    ∃ (g h : Ω → Ω) (ρ : I → I), Spaced B g ∧ StrictMonoOn ρ (raw '' T) ∧ ∀ A ∈ T, Room B g h ρ A := by
  obtain ⟨ρ,u,r⟩ := ranks bT
  obtain ⟨h,m⟩ := radix bT aT r
  choose f p q using fun a : T => allowance (aT _ a.property) (r _ a.property) h
  obtain ⟨g,j,w⟩ := Unary.choose B (First.Small.range f bT)
    (by rintro _ ⟨a,rfl⟩; exact p a)
  refine ⟨g,h,ρ,j,u,fun A a => ?_⟩
  obtain ⟨v,l⟩ := q ⟨A,a⟩ g (w _ (Set.mem_range_self _))
  exact ⟨aT _ a,j,v,(m _ a).1,(m _ a).2,l⟩

end Label
end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.tighten
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.allowance
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.ready
