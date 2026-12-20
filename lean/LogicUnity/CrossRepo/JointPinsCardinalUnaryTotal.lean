import LogicUnity.CrossRepo.JointPinsCardinalUnaryElementary
import LogicUnity.CrossRepo.JointPinsWellorderComparison

/-!
# The simultaneous all-omissions threshold on elementary carriers

One-slot inputs reach exactly the same cardinal obstruction as
arbitrary inputs under one omission. For all omissions the separate
all-orders condition is also necessary. The acting algebra may be
taken faithful and free, with each critical point in a uniform
family of actual ambient critical points.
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

namespace Unary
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


open Expansion
variable (d : Ready A) (t : Pointed A g) (m : C.Natural)
variable (l : ℵ₀ ≤ c) (b : #F ≤ c) (k : c < Order.cof (Set.Iio (seed (M:=M) 1))) (u : ∀ x ∈ F, Single x)

include d t m l b k u in
theorem strong_iff : Strong g Set.univ F c ↔ Full.Limit.Critical :=
  ⟨fun v => (Full.Limit.addresses M).mp (addresses v.on.order),
    fun h => faithful d t m l b k u ((Full.Limit.entries M).mpr
      (Full.Limit.critical_tables.mp h))⟩

include l in
theorem total : EverySingle (M:=M) Set.univ c On ↔ Full.Limit.Critical ∧ c < δ :=
  (models l).trans (and_congr_left' (Full.Limit.addresses M))

include d t m l in
theorem full : EverySingle (M:=M) Set.univ c (Strong g) ↔ Full.Limit.Critical ∧ c < δ :=
  ⟨fun v => (total l).mp (fun F x y => (v F x y).on),
    fun h _ x y => (strong_iff d t m l x h.2 y).mpr h.1⟩

theorem actual (M : NormalMeasure Ω) :
    ∃ g : Ω → Ω, StrictMono g ∧ {x | g x = x} ∈ M.U ∧
      (∀ x : IterUlt M, Actual (trim g x)) ∧
      ∀ c : Cardinal.{u}, ℵ₀ ≤ c →
        (EverySingle (M:=M) Set.univ c (Strong g) ↔
          Full.Limit.Critical ∧ c < Order.cof (Set.Iio (seed (M:=M) 1))) ∧
        (∀ S, Full.Entries M S → c < Order.cof (Set.Iio (seed (M:=M) 1)) →
          EverySingle (M:=M) S c (Strong g)) := by
  obtain ⟨_,_,g,_,d,t,a⟩ := Expansion.ready M
  exact ⟨g,t.strict,t.fixed,Ambient.actual d t,fun c l =>
    ⟨full d t a.natural l,fun _ h k _ b u => faithful d t a.natural l b k u h⟩⟩

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.strong_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.total
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.full
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.actual
