import LogicUnity.CrossRepo.JointPinsCardinalRelabelPair

/-!
# Sharp bounded tests via two infinite relabelings on an actual moving copy
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "δ" => Order.cof (Set.Iio (seed (M:=M) 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy


namespace Relabel
open Reindex (route route_append strict word match_word)
variable {L : Leveled} {l r : List ℕ} {n i j k p q : ℕ} {f g : ℕ → ℕ}

variable (M) in
theorem actual :
    ∃ g₀ : Ω → Ω, Realization.Covers M g₀ ∧
      ∀ (c : Cardinal.{u}), ℵ₀ ≤ c →
        (∀ F : Set I, #F ≤ c → c < selectorSize M →
          (NativePair g₀ F c ↔ Full.Limit.Critical)) ∧
        (∀ F : Set I, #F ≤ c → c < δ → (∀ x ∈ F, Double.Short x) →
          (BinaryPair g₀ F c ↔ Full.Limit.Critical)) ∧
        ((∀ F : Set I, #F ≤ c → (∀ x ∈ F, Double.Short x) → BinaryPair g₀ F c) ↔
          Full.Limit.Critical ∧ c < δ) := by
  obtain ⟨g₀,t,m⟩ := Realization.joint M
  have b := (entry_classification M).symm.trans (slot_unbounded M Set.infinite_univ)
  refine ⟨g₀,t,fun c l => ?_⟩
  simp only [pair_native,pair_binary,← b]
  exact m Set.univ c l

open RealizeQiUniversality (initial root)

variable (M) in
theorem critical_iff :
    Full.Limit.Critical ↔ ∃ (L : Leveled) (e : ℕ → I)
      (t : Full.Tracks ∅ (initial L) (root L) e),
      Good e (cofinal_axis t) staircase_mono ∧
      Good e (cofinal_axis t) (staircase_mono.comp next_mono) := by
  rw [← Full.Limit.addresses M]
  constructor
  · rintro ⟨L,e,t⟩
    exact ⟨L,e,base t,(staircase_test (base t)).mp t⟩
  rintro ⟨L,e,t,q⟩
  exact ⟨L,e,(staircase_test t).mpr q⟩

variable (M) in
theorem slots_iff :
    Full.Limit.Critical ↔ ∃ (L : Leveled) (e : ℕ → I)
      (t : Full.Tracks ∅ (RealizeClosedShifts.system L) (gen L) e),
      Good e (cofinal_axis t) staircase_mono ∧
      Good e (cofinal_axis t) (staircase_mono.comp next_mono) := by
  rw [← slot_unbounded M Set.infinite_univ]
  constructor
  · rintro ⟨L,e,t⟩
    exact ⟨L,e,base t,(staircase_test (base t)).mp t⟩
  rintro ⟨L,e,t,q⟩
  exact ⟨L,e,(staircase_test t).mpr q⟩

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.actual
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.critical_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.slots_iff
