import LogicUnity.CrossRepo.JointPinsCardinalRelabelRecognize

/-!
# Marking the two specified relabelings by actual moving points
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

variable {X H F : Set (IterUlt M)} {S : Set ℕ}
variable {B : EmbeddingAlgebra.{u,0} X} {C : ComposeLaws B} {z : B.A}
variable {a : ℕ → X} {w : Active L ≃ B.A}
local notation "κ" => kappa B z
local notation "σ" => seed (M:=M)
open Realization (Chart map_word map_axis)

variable {g₀ : Ω → Ω} {c : Cardinal.{u}}

def MarkedPair (g₀ : Ω → Ω) (B : EmbeddingAlgebra.{u,0} X) (C : ComposeLaws B) (z : B.A) :=
  ∃ (L : Leveled) (a : ℕ → X) (w : Active L ≃ B.A),
    Chart L B C z a w ∧ (∀ i, (a i).val ∈ Set.range (Full.Thin.trim g₀ : I → I)) ∧
    Gives B (w (arrow L staircase_mono staircase_isolates.ne)) staircase_mono ∧
    Gives B (w (arrow L (staircase_mono.comp next_mono) staircase_isolates.next.ne))
      (staircase_mono.comp next_mono)

theorem marked_iff (s : ∀ i, (κ i).val = σ i) :
    MarkedPair g₀ B C z ↔ Full.Matches Set.univ X B z ∧ Realization.Marked g₀ B C z := by
  constructor
  · rintro ⟨L,a,w,t,m,r⟩
    exact ⟨(two_arrows t s).mpr r,L,a,w,t,m⟩
  rintro ⟨r,L,a,w,t,m⟩
  exact ⟨L,a,w,t,m,(two_arrows t s).mp r⟩

def NativePair (g₀ : Ω → Ω) (F : Set I) (c : Cardinal.{u}) :=
  ∃ (H X : Set I) (B : EmbeddingAlgebra.{u,0} X) (C : ComposeLaws B) (z : B.A),
    F ⊆ H ∧ #X ≤ c ∧ Full.Solution H X B C z ∧ MarkedPair g₀ B C z

def BinaryPair (g₀ : Ω → Ω) (F : Set I) (c : Cardinal.{u}) :=
  ∃ (H X : Set I) (B : EmbeddingAlgebra.{u,0} X) (C : ComposeLaws B) (z : B.A),
    F ⊆ H ∧ #X ≤ c ∧ Unary.Solution H X B C z ∧ MarkedPair g₀ B C z

theorem pair_native :
    NativePair g₀ F c ↔ Realization.Native g₀ Set.univ F c := by
  constructor <;> rintro ⟨H,X,B,C,z,h,p,t,q⟩
  · exact ⟨H,X,B,C,z,h,p,t,(marked_iff t.seeds).mp q⟩
  exact ⟨H,X,B,C,z,h,p,t,(marked_iff t.seeds).mpr q⟩

theorem pair_binary :
    BinaryPair g₀ F c ↔ Realization.Binary g₀ Set.univ F c := by
  constructor <;> rintro ⟨H,X,B,C,z,h,p,t,q⟩
  · exact ⟨H,X,B,C,z,h,p,t,(marked_iff t.axis).mp q⟩
  exact ⟨H,X,B,C,z,h,p,t,(marked_iff t.axis).mpr q⟩

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.marked_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.pair_native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.pair_binary
