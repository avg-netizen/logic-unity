import LogicUnity.CrossRepo.JointPinsCardinalFiniteClassification

/-!
# Full literal agreement classified below the selector bound

An unbounded set of omissions forces the full all-orders condition
even without any cardinal assumption. The marked realization can use
one and the same ambient copy for all sets of omissions.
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

theorem forced (h : Full.NativeOn S Y c) : Test S :=
  (classification M).mp h.addresses

theorem criterion (l : ℵ₀ ≤ c) (d : #Y ≤ c) (u : c < selectorSize M) :
    NativeOn S Y c ↔ Test S :=
  (Native.criterion l d u).symm.trans (classification M)

theorem from_slots (l : ℵ₀ ≤ c) (d : #Y ≤ c) (u : c < selectorSize M) (q : SlotTest S) :
    FaithfulOn S Y c :=
  Native.faithful l d u ((entry_classification M).mpr q)

theorem infinite_forces (h : S.Infinite) (v : NativeOn S Y c) : Full.Limit.Critical :=
  (forced v).2.2 h

theorem infinite_iff (h : S.Infinite) (l : ℵ₀ ≤ c) (d : #Y ≤ c) (u : c < selectorSize M) :
    FaithfulOn S Y c ↔ Full.Limit.Critical :=
  ⟨fun v => infinite_forces h v.native,
    fun t => Native.faithful l d u ((slot_unbounded M h).mpr t)⟩

theorem periods_all :
    (∀ S : Set ℕ, S.Finite → Test S) ↔ FTotal ∧ ∀ i, Periods i := by
  constructor
  · intro h
    exact ⟨(h ∅ Set.finite_empty).1,fun i =>
      (h _ (Set.finite_Iic (i+1))).2.1 i (Upper.initial i)⟩
  exact fun h _ t => (finite_test t).mpr ⟨h.1,fun i _ => h.2 i⟩

theorem finite_all (l : ℵ₀ ≤ c) (d : #Y ≤ c) (u : c < selectorSize M) :
    (∀ S : Set ℕ, S.Finite → NativeOn S Y c) ↔ FTotal ∧ ∀ i, Periods i :=
  (forall_congr' fun _ => imp_congr_right fun _ => criterion l d u).trans periods_all

variable (M) in
theorem ambient :
    ∃ g : Ω → Ω, StrictMono g ∧ {x | g x = x} ∈ M.U ∧
      (∀ x : I, Expansion.Actual (Full.Thin.trim g x)) ∧
      ∀ (S : Set ℕ) (c : Cardinal.{u}), ℵ₀ ≤ c → c < selectorSize M →
        (Expansion.Every (M:=M) S c (Expansion.MarkedOn g) ↔ Test S) ∧
        (SlotTest S → Expansion.Every (M:=M) S c (Expansion.MarkedFaithful g)) ∧
        (S.Infinite → (Expansion.Every (M:=M) S c (Expansion.MarkedFaithful g) ↔
          Full.Limit.Critical)) := by
  obtain ⟨g,t,a,q,w⟩ := Expansion.realized M
  refine ⟨g,t,a,q,fun S c l u => ?_⟩
  obtain ⟨f,r⟩ := w S c l
  refine ⟨⟨fun h => forced (h ∅ (by simp)).native,
    fun h => f.mp fun _ d => (criterion l d u).mpr h⟩,
    fun v => r.mp fun _ d => from_slots l d u v,fun b => ?_⟩
  exact ⟨fun h => infinite_forces b ((h ∅ (by simp)).native).native,
    fun p => r.mp fun _ d => (infinite_iff b l d u).mpr p⟩

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.forced
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.criterion
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.infinite_forces
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.infinite_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.periods_all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.finite_all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.ambient
