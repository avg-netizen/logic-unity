import LogicUnity.CrossRepo.JointPinsCardinalFiniteSlot

/-!
# Sharp simultaneous thresholds for every set of omissions

The classification applies uniformly to all binary input families.
Every infinite set has the same free faithful threshold as the full
set, and can in fact be met by a single solution for that full set.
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

namespace Segment

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full
open Full.Limit
universe w
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
variable {a b : Ω} {F : Finset Ω} {n i j k r : ℕ}
variable {g : Ω → State Ω → Ω} {t : ℕ → Ω}
local notation "ax" => kappa D z
local notation "lev" => Blocks.floor (kappa D z)

variable {e : ℕ → IterUlt M} {S : Set ℕ}

open Proofs.III25 AppMovingHighKey
variable {c : Cardinal.{u}} {Y : Set (IterUlt M)}
local notation "δ" => Order.cof (Set.Iio (s 1))

theorem all_rows : SlotTest S ↔ Test S ∧ ∀ j, Upper S j → Ties j := by
  constructor
  · rintro ⟨t,v,w⟩
    exact ⟨⟨t,fun j b => (slot_square_iff.mp (v j b)).1.2,w⟩,
      fun j b => (slot_square_iff.mp (v j b)).2⟩
  rintro ⟨⟨t,v,w⟩,u⟩
  exact ⟨t,fun j b => slot_square_iff.mpr ⟨⟨t,v j b⟩,u j b⟩,w⟩

theorem pointwise (l : ℵ₀ ≤ c) (d : #Y ≤ c) (u : c < δ) (t : ∀ x ∈ Y, Double.Short x) :
    Unary.On S Y c ↔ Test S :=
  (Double.pointwise l d u t).trans (classification M)

theorem models (l : ℵ₀ ≤ c) :
    (∀ F : Set I, #F ≤ c → (∀ x ∈ F, Double.Short x) → Unary.On S F c) ↔
      Test S ∧ c < δ :=
  (Double.models l).trans (and_congr_left' (classification M))

theorem orders (l : ℵ₀ ≤ c) :
    (∀ F : Set I, #F ≤ c → (∀ x ∈ F, Double.Short x) → Expansion.OrderOn S F c) ↔
      Test S ∧ c < δ :=
  (Double.orders l).trans (and_congr_left' (classification M))

theorem finite_models (l : ℵ₀ ≤ c) :
    (∀ S : Set ℕ, S.Finite → ∀ F : Set I, #F ≤ c →
      (∀ x ∈ F, Double.Short x) → Unary.On S F c) ↔ (FTotal ∧ ∀ i, Periods i) ∧ c < δ := by
  constructor
  · intro h
    exact ⟨periods_all.mp (fun _ m => ((models l).mp (h _ m)).1),
      ((models l).mp (h ∅ Set.finite_empty)).2⟩
  exact fun h _ m => (models l).mpr ⟨periods_all.mpr h.1 _ m,h.2⟩

variable (M) in
theorem actual :
    ∃ g : Ω → Ω, StrictMono g ∧ {x | g x = x} ∈ M.U ∧
      (∀ x : I, Expansion.Actual (Full.Thin.trim g x)) ∧
      ∀ (S : Set ℕ) (c : Cardinal.{u}), ℵ₀ ≤ c →
        (SlotTest S → c < δ →
          ∀ F : Set I, #F ≤ c → (∀ x ∈ F, Double.Short x) → Unary.Strong g S F c) ∧
        (S.Infinite →
          ((∀ F : Set I, #F ≤ c → (∀ x ∈ F, Double.Short x) → Unary.Strong g S F c) ↔
            Full.Limit.Critical ∧ c < δ)) := by
  obtain ⟨g,t,a,r,q⟩ := Double.actual M
  refine ⟨g,t,a,r,fun S c l => ⟨fun u => (q c l).2 _ ((entry_classification M).mpr u),
    fun b => ⟨?_,?_⟩⟩⟩
  · intro v
    obtain ⟨m,h⟩ := (models (S:=S) (M:=M) l).mp fun _ d y => (v _ d y).on
    exact ⟨m.2.2 b,h⟩
  exact fun h => (q c l).2 _ ((slot_unbounded M b).mpr h.1) h.2

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.all_rows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.pointwise
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.models
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.orders
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.finite_models
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.actual
