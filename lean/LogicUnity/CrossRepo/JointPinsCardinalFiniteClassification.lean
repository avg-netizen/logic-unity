import LogicUnity.CrossRepo.JointPinsCardinalFiniteUnbounded

/-!
# Classification of address tests for every set of omissions

An empty set or singleton needs only totality. With a finite upper
end and at least two omissions, a single comparison suffices. With
no upper end, even a sparse set forces the full test.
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

variable (M) in
theorem single (u : S.Subsingleton) (b : Blocks (kappa D z)) :
    ∃ e : ℕ → I, Tracks S D z e := by
  have h : ∃ i, ∀ j ∈ S, j = i := by
    by_cases a : S.Nonempty
    · obtain ⟨i,q⟩ := a
      exact ⟨i,fun j t => u t q⟩
    exact ⟨0,fun j t => (a ⟨j,t⟩).elim⟩
  obtain ⟨i,p⟩ := h
  let v := AnySlot.indices D z (n:=i) b.zero
  obtain ⟨f,d,c,w⟩ := v.inverse (First.Small.nat (M:=M) s)
  refine ⟨f ∘ s,fun _ _ l => c (Set.mem_range_self _) (Set.mem_range_self _)
    (seed_strictMono M l),fun j => ?_,fun j q t => ?_⟩
  · exact (congrArg f (shift_seed M _ v.mono j).symm).trans (d _)
  rw [p j q]
  exact (congrArg f (shift_seed M _ v.inc t).symm).trans (w _ (Set.mem_range_self _))

def Test (S : Set ℕ) :=
  FTotal ∧ (∀ j, Upper S j → Periods j) ∧ (S.Infinite → Full.Limit.Critical)

def SlotTest (S : Set ℕ) :=
  FTotal ∧ (∀ j, Upper S j → SlotSquare j) ∧ (S.Infinite → Full.Limit.Critical)

variable (M) in
theorem classification : Full.Addresses M S ↔ Test S := by
  constructor
  · intro h
    obtain ⟨L,_⟩ := (show Full.Addresses M S from h)
    exact ⟨omega_forces (initial L) (root L),fun _ u => ((addresses M u).mp h).2,
      fun u => (unbounded M u).mp h⟩
  rintro ⟨t,p,a⟩
  by_cases l : S.Subsingleton
  · let L := leveled_of_F t
    exact ⟨L,single M l (critical_base L)⟩
  rcases S.finite_or_infinite with u|u
  · obtain ⟨j,b⟩ := Upper.of_finite u l
    exact (addresses M b).mpr ⟨t,p _ b⟩
  exact (unbounded M u).mpr (a u)

variable (M) in
theorem entry_classification : Full.Entries M S ↔ SlotTest S := by
  constructor
  · intro h
    exact ⟨((classification M).mp h.addresses).1,fun _ u => (entries M u).mp h,
      fun u => (slot_unbounded M u).mp h⟩
  rintro ⟨t,p,a⟩
  by_cases l : S.Subsingleton
  · let L := leveled_of_F t
    exact ⟨L,single M l (Full.generator L)⟩
  rcases S.finite_or_infinite with u|u
  · obtain ⟨j,b⟩ := Upper.of_finite u l
    exact (entries M b).mpr (p _ b)
  exact (slot_unbounded M u).mpr (a u)

theorem finite_test (u : S.Finite) : Test S ↔ FTotal ∧ ∀ j, Upper S j → Periods j :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun h' => (h' u).elim⟩⟩

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.single
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.classification
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.entry_classification
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.finite_test
