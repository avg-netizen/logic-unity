import LogicUnity.CrossRepo.JointPinsCardinalRealizedRank

/-!
# The completed chart marked by actual ambient points

Global agreement with the prescribed omissions on a marked model
already implies the full entry test. Marking is required for every
slot, hence in particular at every critical point.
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

def Marked (g : Ω → Ω) (B : EmbeddingAlgebra X) (C : ComposeLaws B) (z : B.A) :=
  ∃ (L : Leveled) (p : ℕ → X) (w : Active L ≃ B.A),
    Chart L B C z p w ∧ ∀ i, (p i).val ∈ Set.range (Full.Thin.trim g : I → I)

theorem critical_marks (t : Marked g B C z) : Expansion.Marks g B := by
  obtain ⟨L,p,w,m,h⟩ := t
  intro a
  obtain ⟨b,rfl⟩ := w.surjective a
  rw [←m.crit]
  exact h _

theorem entries (t : Marked g B C z) (h : Full.Matches S X B z) : Full.Entries M S := by
  obtain ⟨L,p,w,m,_⟩ := t
  refine ⟨L,Subtype.val ∘ p, (Subtype.strictMono_coe _).comp m.strict,?_,?_⟩
  · intro n
    rw [Function.comp_apply,map_axis m]
    exact h.axis _
  intro i b n
  rw [Function.comp_apply,act_word m]
  exact h.keeps i b _

def Native (g : Ω → Ω) (S : Set ℕ) (F : Set I) (c : Cardinal.{u}) :=
  ∃ (H X : Set I) (B : EmbeddingAlgebra.{u,0} X) (C : ComposeLaws B) (z : B.A),
    F ⊆ H ∧ #X ≤ c ∧ Full.Solution H X B C z ∧ Full.Matches S X B z ∧ Marked g B C z

def Binary (g : Ω → Ω) (S : Set ℕ) (F : Set I) (c : Cardinal.{u}) :=
  ∃ (H X : Set I) (B : EmbeddingAlgebra.{u,0} X) (C : ComposeLaws B) (z : B.A),
    F ⊆ H ∧ #X ≤ c ∧ Unary.Solution H X B C z ∧ Full.Matches S X B z ∧ Marked g B C z

theorem Native.solution (t : Native g S F c) : Expansion.MarkedFaithful g S F c := by
  obtain ⟨H,X,B,C,z,d,l,m,b,h⟩ := t
  exact ⟨H,X,B,C,z,d,l,m,b,critical_marks h⟩

theorem Binary.solution (t : Binary g S F c) : Unary.Strong g S F c := by
  obtain ⟨H,X,B,C,z,d,l,m,b,h⟩ := t
  exact ⟨H,X,B,C,z,d,l,m,b,critical_marks h⟩

theorem Native.required (t : Native g S F c) : SlotTest S := by
  obtain ⟨_,_,_,_,_,_,_,_,b,h⟩ := t
  exact (entry_classification M).mp (entries h b)

theorem Binary.required (t : Binary g S F c) : SlotTest S := by
  obtain ⟨_,_,_,_,_,_,_,_,b,h⟩ := t
  exact (entry_classification M).mp (entries h b)

end Realization

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.critical_marks
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.entries
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.Native.solution
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.Binary.solution
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.Native.required
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.Binary.required
