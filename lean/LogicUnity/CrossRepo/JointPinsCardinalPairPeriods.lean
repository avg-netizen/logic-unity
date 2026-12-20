import LogicUnity.CrossRepo.JointPinsCardinalPairSquare
import LogicUnity.CrossRepo.LaverUChain

/-!
# The first pair is equivalent to a classical finite-table question

In the critical order, literal simultaneous agreement is exactly
totality of F together with the row-one versus row-two period law.
In particular the latter is also sufficient once totality is given.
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

namespace Duo
variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

variable {V : Moves ℕ} {p : ℕ → ℕ} {n i j k : ℕ}
variable {f g : ℕ → IterUlt M}
local notation "R" => actual M

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full

variable {B : EmbeddingAlgebra.{0,v} ℕ} {z : B.A} {e : ℕ → IterUlt M}
variable {S : Set ℕ} {c : Cardinal.{u}} {F : Set (IterUlt M)}
local notation "δ" => Order.cof (Set.Iio (s 1))

open AppMovingHighKey

theorem critical_square (L : Leveled) :
    Laws (pair (initial L) (root L)) ↔ GenPeriods := by
  rw [square, LaverUChain.genPeriods_iff_sqTerm L]
  apply forall_congr'
  intro i
  change (initial L).act (uWord (initial L) (root L) 1) i ≤
      (initial L).act (uWord (initial L) (root L) 0) i ↔ _
  rw [Full.moves_nat,Full.moves_nat]
  rfl

theorem critical_iff : Critical ↔ FTotal ∧ GenPeriods := by
  constructor
  · rintro ⟨L,h⟩
    exact ⟨omega_forces (initial L) (root L),(critical_square L).mp h⟩
  rintro ⟨t,q⟩
  exact ⟨leveled_of_F t,(critical_square _).mpr q⟩

variable (M) in
theorem finite_test : Addresses M {0,1} ↔ FTotal ∧ GenPeriods :=
  (addresses M).trans critical_iff

theorem period_needed (a : 0 ∈ S) (b : 1 ∈ S) (h : NativeOn S F c) :
    FTotal ∧ GenPeriods :=
  critical_iff.mp (necessary h.addresses a b)

theorem period_native (l : ℵ₀ ≤ c) (d : #F ≤ c) (u : c < selectorSize M) :
    NativeOn {0,1} F c ↔ FTotal ∧ GenPeriods :=
  (native l d u).trans critical_iff

theorem period_models (l : ℵ₀ ≤ c) :
    (∀ F : Set I, #F ≤ c → (∀ x ∈ F, Double.Short x) → Unary.On {0,1} F c) ↔
      (FTotal ∧ GenPeriods) ∧ c < δ :=
  (models l).trans (and_congr_left' critical_iff)

theorem period_orders (l : ℵ₀ ≤ c) :
    (∀ F : Set I, #F ≤ c → (∀ x ∈ F, Double.Short x) → Expansion.OrderOn {0,1} F c) ↔
      (FTotal ∧ GenPeriods) ∧ c < δ :=
  (orders l).trans (and_congr_left' critical_iff)

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.critical_square
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.critical_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.finite_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.period_needed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.period_native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.period_models
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.period_orders
