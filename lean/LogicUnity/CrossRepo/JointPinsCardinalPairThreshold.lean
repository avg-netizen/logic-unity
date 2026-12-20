import LogicUnity.CrossRepo.JointPinsCardinalPairTracks

/-!
# Threshold consequences of the two arithmetic tests

For arbitrary parameters the criterion already decides literal native
agreement throughout the selector range. For all binary parameters
together it decides the signed elementary problem up to the exact
threshold, without any selector hypothesis.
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

theorem native (l : ℵ₀ ≤ c) (d : #F ≤ c) (u : c < selectorSize M) :
    NativeOn {0,1} F c ↔ Critical :=
  (Native.criterion l d u).symm.trans (addresses M)

theorem faithful (l : ℵ₀ ≤ c) (d : #F ≤ c) (u : c < selectorSize M) (h : Tables) :
    FaithfulOn {0,1} F c := Native.faithful l d u ((entries M).mpr h)

theorem pointwise (l : ℵ₀ ≤ c) (d : #F ≤ c) (u : c < δ) (t : ∀ x ∈ F, Double.Short x) :
    Unary.On {0,1} F c ↔ Critical :=
  (Double.pointwise l d u t).trans (addresses M)

theorem models (l : ℵ₀ ≤ c) :
    (∀ F : Set I, #F ≤ c → (∀ x ∈ F, Double.Short x) → Unary.On {0,1} F c) ↔
      Critical ∧ c < δ :=
  (Double.models l).trans (and_congr_left' (addresses M))

theorem orders (l : ℵ₀ ≤ c) :
    (∀ F : Set I, #F ≤ c → (∀ x ∈ F, Double.Short x) → Expansion.OrderOn {0,1} F c) ↔
      Critical ∧ c < δ :=
  (Double.orders l).trans (and_congr_left' (addresses M))

variable (M) in
theorem moving :
    ∃ g : Ω → Ω, StrictMono g ∧ {x | g x = x} ∈ M.U ∧
      (∀ x : I, Expansion.Actual (Full.Thin.trim g x)) ∧
      ∀ c : Cardinal.{u}, ℵ₀ ≤ c →
        (c < selectorSize M →
          ((Expansion.Every (M:=M) {0,1} c (Expansion.MarkedOn g) ↔ Critical) ∧
            (Tables → Expansion.Every (M:=M) {0,1} c (Expansion.MarkedFaithful g)))) ∧
        (Tables → c < δ →
          ∀ F : Set I, #F ≤ c → (∀ x ∈ F, Double.Short x) → Unary.Strong g {0,1} F c) := by
  obtain ⟨_,_,g,_,v,t,w⟩ := Expansion.ready M
  refine ⟨g,t.strict,t.fixed,Expansion.Ambient.actual v t,fun c l => ⟨?_,?_⟩⟩
  · intro u
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩
    · exact (native l (by simp : #(∅ : Set I) ≤ c) u).mp (h ∅ (by simp)).native
    · exact Expansion.marked_native v t w.natural l ((Expansion.native_iff l).mp
        fun _ d => (native l d u).mpr h)
    exact Expansion.marked_faithful v t w.natural l ((Expansion.faithful_iff l).mp
      fun _ d => faithful l d u h)
  intro h b F d y
  exact Shape.faithful v t w.natural Shape.doubleStable Shape.doubleCopies l d b y
    ((entries M).mpr h)

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.pointwise
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.models
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.orders
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.moving
