import LogicUnity.CrossRepo.JointPinsCardinalRelabelTwo

/-!
# Literal realization of bounded families and a two-arrow test on the whole carrier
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

variable (t₀ : Chart L B C z a w)
include t₀

theorem gives_iff (d : Covers B z) (h : StrictMono f) (u : f ≠ id) :
    Gives B (w (arrow L h u)) h ↔ Good (Subtype.val : X → I) d h := by
  unfold Good
  rw [← run_walk t₀ d h,run_eq h u]
  rfl

theorem endpoints (t : Full.Matches S X B z) (p : i ∈ S) (q : n ∈ S)
    (h : StrictMono f) (u : f ≠ id) (r : ∀ j < i, f j = j) (b : Reindex.Tail f n) :
    Gives B (w (arrow L h u)) h ∧ ∃! c, Gives B c h := by
  have y := interval t p q
  have v := (window h).mpr ⟨r,b⟩
  exact ⟨gives t₀ y h u v,universal t₀ y h u v⟩

theorem unbounded_family (t : Full.Matches S X B z) (p : i ∈ S) (q : S.Infinite)
    (h : StrictMono f) (u : f ≠ id) (r : ∀ j < i, f j = j) :
    Gives B (w (arrow L h u)) h ∧ ∃! c, Gives B c h := by
  have y := rays t p q
  have v := (upper h).mpr r
  exact ⟨gives t₀ y h u v,universal t₀ y h u v⟩

theorem recognize (d : ∀ n, (κ n).val = σ n) (h : StrictMono f) (p : Isolates f) :
    Full.Matches Set.univ X B z ↔
    Gives B (w (arrow L h p.ne)) h ∧
    Gives B (w (arrow L (h.comp next_mono) p.next.ne)) (h.comp next_mono) := by
  have b : Full.Matches ∅ X B z := ⟨Subtype.strictMono_coe _,d,by simp⟩
  rw [gives_iff t₀ (covered b),gives_iff t₀ (covered b)]
  exact two b h p

theorem two_arrows (d : ∀ n, (κ n).val = σ n) :
    Full.Matches Set.univ X B z ↔
    Gives B (w (arrow L staircase_mono staircase_isolates.ne)) staircase_mono ∧
    Gives B (w (arrow L (staircase_mono.comp next_mono) staircase_isolates.next.ne))
      (staircase_mono.comp next_mono) :=
  recognize t₀ d staircase_mono staircase_isolates

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.gives_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.endpoints
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.unbounded_family
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.recognize
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.two_arrows
