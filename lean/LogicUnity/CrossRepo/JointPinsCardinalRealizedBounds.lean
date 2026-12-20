import LogicUnity.CrossRepo.JointPinsCardinalRealizedNative

/-!
# Exact slot-test boundaries on one actual marked copy

No rank hypothesis is needed for the equivalences. A rank
embedding removes all the finite conditions and supplies a
concrete second realization of the complete action.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "δ" => Order.cof (Set.Iio (s 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy

namespace Realization
variable {L : Leveled}
local notation "S₀" => RealizeClosedShifts.system L
local notation "C₀" => RealizeClosedShifts.compositions L

variable {H X Y F D : Set (IterUlt M)} {S : Set ℕ} {e : ℕ → IterUlt M}
variable {B : EmbeddingAlgebra.{u,0} X} {C : ComposeLaws B} {z : B.A}
variable {g : Ω → Ω} {c : Cardinal.{u}}

def Covers (M : NormalMeasure Ω) (g : Ω → Ω) :=
  StrictMono g ∧ {x | g x = x} ∈ M.U ∧
  ∀ x : IterUlt M, Expansion.Actual (Full.Thin.trim g x)

variable (M) in
theorem joint :
    ∃ g : Ω → Ω, Covers M g ∧
      ∀ (S : Set ℕ) (c : Cardinal.{u}), ℵ₀ ≤ c →
        (∀ F : Set I, #F ≤ c → c < selectorSize M → (Native g S F c ↔ SlotTest S)) ∧
        (∀ F : Set I, #F ≤ c → c < δ → (∀ x ∈ F, Double.Short x) →
          (Binary g S F c ↔ SlotTest S)) ∧
        ((∀ F : Set I, #F ≤ c → (∀ x ∈ F, Double.Short x) → Binary g S F c) ↔
          SlotTest S ∧ c < δ) := by
  obtain ⟨_,_,g,_,d,t,m⟩ := Expansion.ready M
  refine ⟨g,⟨t.strict,t.fixed,Expansion.Ambient.actual d t⟩,fun S c l => ⟨?_,?_,?_,?_⟩⟩
  · exact fun _ b k => ⟨Native.required,fun h =>
      native d t m.natural l b k ((entry_classification M).mpr h)⟩
  · exact fun _ b k u => ⟨Binary.required,fun h =>
      binary d t m.natural l b k u ((entry_classification M).mpr h)⟩
  · intro h
    exact ⟨(h ∅ (by simp) (by simp)).required,((models (S:=S) (M:=M) l).mp
      fun _ b u => (h _ b u).solution.on).2⟩
  exact fun h _ b u => binary d t m.natural l b h.2 u ((entry_classification M).mpr h.1)

variable {o : Ordinal.{v}} (ho : Order.IsSuccPrelimit o)
variable (a : RankEmbedding o) (w : MovesObject a)
include ho w

variable (M) in
theorem rank_joint :
    ∃ g : Ω → Ω, Covers M g ∧
      ∀ (S : Set ℕ) (c : Cardinal.{u}), ℵ₀ ≤ c →
        (∀ F : Set I, #F ≤ c → c < selectorSize M →
          (Native g S F c ↔ S.Finite ∨ Full.Limit.Critical)) ∧
        (∀ F : Set I, #F ≤ c → c < δ → (∀ x ∈ F, Double.Short x) →
          (Binary g S F c ↔ S.Finite ∨ Full.Limit.Critical)) ∧
        ((∀ F : Set I, #F ≤ c → (∀ x ∈ F, Double.Short x) → Binary g S F c) ↔
          (S.Finite ∨ Full.Limit.Critical) ∧ c < δ) := by
  obtain ⟨g,m,b⟩ := joint M
  refine ⟨g,m,fun S c l => ?_⟩
  rw [←rank_slot ho a w]
  exact b S c l

end Realization

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.joint
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.rank_joint
