import LogicUnity.CrossRepo.JointPinsCardinalGapFrames
import LogicUnity.CrossRepo.JointPinsFullLimitSlots
import LogicUnity.CrossRepo.AppMovingJumpValuation

/-!
# Source-dependent thresholds for the frame construction

The critical enumeration first skips index three. The enumeration
of finite entries first skips index two. Thus the former permits
every support below the cost at two and the latter every support
below the cost at one, sharply in both cases.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full (Pattern Frame Solution NativeOn FaithfulOn Matches)
variable {c : Cardinal.{u}} {i : ℕ}

open AppMovingJumpValuation (sigAt_iff sigAt_u1 sigAt_u2 sigAt_u3)

variable (L : Leveled)
local notation "P" => kappa (RealizeQiUniversality.initial L) (root L)
local notation "Q" => kappa (system L) (gen L)

theorem critical_indices : P 1 = 1 ∧ P 2 = 2 ∧ P 3 = 4 := by
  simp only [Full.address_nat]
  exact ⟨(sigAt_iff L _ _).mp sigAt_u1,(sigAt_iff L _ _).mp sigAt_u2,
    (sigAt_iff L _ _).mp sigAt_u3⟩

theorem entry_indices : Q 1 = 1 ∧ Q 2 = 3 := by
  have v := critical_indices L
  rw [←Full.Limit.dyadic_base,←Full.Limit.dyadic_base,v.1,v.2.1]
  decide

theorem critical : First P 2 := by
  obtain ⟨a,b,t⟩ := critical_indices L
  refine ⟨by rw [b,t]; decide,?_⟩
  intro j h
  interval_cases j
  · rw [Full.at_zero]
    exact a
  rw [a]
  exact b

theorem entry : First Q 1 := by
  obtain ⟨a,b⟩ := entry_indices L
  refine ⟨by rw [a,b]; decide,?_⟩
  intro j h
  interval_cases j
  rw [(Full.generator L).zero]
  exact a

theorem source_bounds (M : NormalMeasure Ω) (l : ℵ₀ ≤ c) :
    (Universal M P c ↔ c < cost M 2) ∧ (Universal M Q c ↔ c < cost M 1) :=
  ⟨first_gap M l (kappa_strictMono _ _) (Full.at_zero L) (critical L),
    first_gap M l (Full.generator L).mono (Full.generator L).zero (entry L)⟩

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.critical_indices
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.entry_indices
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.entry
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.source_bounds
