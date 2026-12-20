import LogicUnity.CrossRepo.JointPinsCardinalDoubleModel

/-!
# Simultaneous sharp threshold on all inputs of arity at most two

The terms may mix any two distinct slots, and their coefficients
may be arbitrary. The marked copy is chosen once, before taking
the cardinal, the input family, or the set of omissions.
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
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))



open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}

open Full.Thin (trim)
variable {B : Columns.Tails Ω}

variable {A : Atlas M H} {C : Atlas.Code A}
variable {X Y D Z T : Set (IterUlt M)} {w : ℕ → IterUlt M} {S : Set ℕ}
local notation "O" => AnySlot.zero M

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)


open Shape

theorem pointwise (l : ℵ₀ ≤ c) (b : #F ≤ c) (k : c < δ) (u : ∀ x ∈ F, Short x) :
    Unary.On S F c ↔ Full.Addresses M S :=
  Shape.pointwise doubleStable doubleCopies l b k u

theorem models (l : ℵ₀ ≤ c) :
    (∀ F : Set I, #F ≤ c → (∀ x ∈ F, Short x) → Unary.On S F c) ↔
      Full.Addresses M S ∧ c < δ :=
  Shape.models doubleStable doubleCopies l

theorem orders (l : ℵ₀ ≤ c) :
    (∀ F : Set I, #F ≤ c → (∀ x ∈ F, Short x) → Expansion.OrderOn S F c) ↔
      Full.Addresses M S ∧ c < δ :=
  Shape.orders doubleStable doubleCopies l

theorem actual (M : NormalMeasure Ω) :
    ∃ g : Ω → Ω, StrictMono g ∧ {x | g x = x} ∈ M.U ∧
      (∀ x : IterUlt M, Expansion.Actual (trim g x)) ∧
      ∀ c : Cardinal.{u}, ℵ₀ ≤ c →
        ((∀ F : Set (IterUlt M), #F ≤ c → (∀ x ∈ F, Short x) → Strong g Set.univ F c) ↔
          Full.Limit.Critical ∧ c < Order.cof (Set.Iio (seed (M:=M) 1))) ∧
        (∀ S, Full.Entries M S → c < Order.cof (Set.Iio (seed (M:=M) 1)) →
          ∀ F : Set (IterUlt M), #F ≤ c → (∀ x ∈ F, Short x) → Strong g S F c) := by
  obtain ⟨_,_,g,_,d,t,a⟩ := Expansion.ready M
  exact ⟨g,t.strict,t.fixed,Expansion.Ambient.actual d t,fun c l =>
    ⟨Shape.complete d t a.natural doubleStable doubleCopies l,fun _ h k _ b u =>
      Shape.faithful d t a.natural doubleStable doubleCopies l b k u h⟩⟩

end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.pointwise
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.models
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.orders
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.actual
