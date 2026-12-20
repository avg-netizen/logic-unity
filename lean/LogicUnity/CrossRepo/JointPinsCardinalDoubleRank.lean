import LogicUnity.CrossRepo.JointPinsCardinalDoubleOrder

/-!
# Simultaneous ranks and a common radix

An order retraction for the second-slot shift assigns distinct
ordered unary ranks to every term in the chosen family. Cofinality
at the first gap bounds all those ranks and all the last labels.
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

include bT

theorem ranks : ∃ ρ : I → I, StrictMonoOn ρ (raw '' T) ∧ ∀ A ∈ T, Band 0 (ρ A.raw) := by
  have u : First.Small (raw '' T) := mk_image_le.trans_lt bT
  obtain ⟨ρ,k,m⟩ := Ground.inverse ((u.insert (s 2)).insert (s 0))
  have l : ρ (s 0) = s 0 :=
    (congrArg ρ (shift_seed M _ skipSecond_strict 0).symm).trans (k _)
  have w : ρ (s 2) = s 1 :=
    (congrArg ρ (shift_seed M _ skipSecond_strict 1).symm).trans (k _)
  refine ⟨ρ,fun _ h _ y => (m.order (.inr (.inr h)) (.inr (.inr y))).mp,?_⟩
  intro A a
  have r : A.raw ∈ insert (s 0) (insert (s 2) (raw '' T)) := .inr (.inr ⟨_,a,rfl⟩)
  exact ⟨l.symm.trans_le ((m.order (.inl rfl) r).mp
    ((seed_strictMono M (show 0 < 1 by decide)).trans_le A.test.input.1)).le,
    ((m.order r (.inr (.inl rfl))).mp A.test.input.2).trans_eq w⟩

include aT in
theorem radix (r : ∀ A ∈ T, Band 0 (ρ A.raw)) :
    ∃ h, ∀ A ∈ T, A.high < unaryAt M (top A.high) h ∧ ρ A.raw < unaryAt M 0 h := by
  choose f m _ using fun a : T => unaryAt_cofinal_below_nextSeed M (top a.val.high)
    (at_top ((aT a.val a.property).trans a.val.le)).2
  let u (a : T) := max (ρ a.val.raw) (unaryAt M 0 (f a))
  have d : First.Small (Set.range u) := First.Small.range u bT
  obtain ⟨x,k,e⟩ := AnySlot.wide_one M _ d (by
    rintro _ ⟨a,rfl⟩
    exact max_lt (r _ a.property).2 (unaryAt_lt_nextSeed _ _ _))
  obtain ⟨h,l,_⟩ := unaryAt_cofinal_below_nextSeed M 0 k
  refine ⟨h,fun A a => ?_⟩
  have j := (e _ (Set.mem_range_self (⟨A,a⟩ : T))).trans l
  have r' := strict (top A.high) ((le_max_right _ _).trans_lt j)
  rw [line_unary,line_unary] at r'
  exact ⟨(m ⟨A,a⟩).trans r',(le_max_left _ _).trans_lt j⟩

end Label
end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.ranks
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.radix
