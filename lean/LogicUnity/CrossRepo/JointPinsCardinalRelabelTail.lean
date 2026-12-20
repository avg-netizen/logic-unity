import LogicUnity.CrossRepo.JointPinsCardinalRelabelCompose

/-!
# Splitting any increasing map after a finite prefix

The first factor agrees on the chosen prefix and translates
thereafter. The residual factor fixes the entire prefix.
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

theorem split (h : StrictMono f) (n : ℕ) :
    ∃ (l : List ℕ) (g : ℕ → ℕ), StrictMono g ∧
      (∀ i < n, g i = i) ∧ f = route l ∘ g := by
  let c := f n - n
  let u := fun i => if i < n then f i else i+c
  let v := fun i => if i < n then i else f i-c
  have b : n + c = f n := Nat.add_sub_of_le (h.id_le n)
  have d (i) (p : n ≤ i) : n ≤ f i - c := by
    have := h.monotone p
    omega
  have x : StrictMono u := by
    intro i j p
    unfold u
    split_ifs with t w w
    · exact h p
    · exact (h t).trans_le (b.ge.trans (Nat.add_le_add_right (not_lt.mp w) _))
    · omega
    · exact Nat.add_lt_add_right p _
  have y : StrictMono v := by
    intro i j p
    unfold v
    split_ifs with t w w
    · exact p
    · exact t.trans_le (d j (not_lt.mp w))
    · omega
    · have l := h.monotone (not_lt.mp t)
      have := h p
      omega
  obtain ⟨l,t⟩ := Reindex.translated x (show ∀ i ≥ n, u i = i + c from
    fun i p => if_neg (not_lt.mpr p))
  refine ⟨l,v,y,fun _ p => if_pos p,?_⟩
  funext i
  rw [Function.comp_apply,t]
  by_cases p : i < n
  · simp [u,v,p]
  have k := h.monotone (not_lt.mp p)
  simp only [u,v,if_neg p,if_neg (not_lt.mpr (d i (not_lt.mp p)))]
  omega

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.split
