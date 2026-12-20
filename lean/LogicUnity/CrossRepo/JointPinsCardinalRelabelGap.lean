import LogicUnity.CrossRepo.JointPinsCardinalRelabelPrune
import LogicUnity.CrossRepo.JointPinsRankReindexPartial

/-!
# A whole interval of omitted slots lies in a single target block

The claim applies to all dyadic slots strictly between the two
endpoint iterates. In particular every skipped critical iterate
in this interval misses the critical orbit after application.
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

variable (L : Leveled)
local notation "S₀" => RealizeClosedShifts.system L
local notation "C₀" => RealizeClosedShifts.compositions L
local notation "κ₀" => kappa S₀ (gen L)
open Full.Limit (step read_slot)

open RealizeDyadicApplication (query)
open Reindex (initial initial_on initial_after initial_mono remainder remainder_mono remainder_on factor)
local notation "Q₀" => onSlots L

theorem hit (h : StrictMono f) (k : StrictMono g) (n : ℕ) :
    query (Q₀ h) (Q₀ k) (κ₀ (f n)) = κ₀ (f (g n)) := by
  rw [← acts L h n,(closed L h).intertwines (closed L k),acts,acts]

theorem gap (h : StrictMono f) (k : StrictMono g) (m : n < g n)
    (p : κ₀ (f n) < i) (q : i < κ₀ (f (n+1))) :
    κ₀ (f (g n)) < query (Q₀ h) (Q₀ k) i ∧
      query (Q₀ h) (Q₀ k) i < κ₀ (f (g n)+1) := by
  refine ⟨(hit L h k n).symm.trans_lt (((closed L h).product (closed L k)).mono p),?_⟩
  have w := hit L (initial_mono h (g n)) (initial_mono k n) (n+1)
  have s : initial g n (n+1) = g n + 1 := by
    rw [initial_after _ _ (Nat.le_succ _)]
    omega
  have d : initial f (g n) (g n + 1) = f (g n) + 1 := by
    rw [initial_after _ _ (Nat.le_succ _), Nat.succ_add,
      Nat.add_sub_of_le (show g n ≤ f (g n) from h.id_le (g n))]
  rw [initial_on h (show n+1 ≤ g n from m),s,d] at w
  exact (prune L h k m q).trans_lt
    ((((closed L (initial_mono h (g n))).product
      (closed L (initial_mono k n))).mono q).trans_eq w)

theorem graph (h : StrictMono f) (k : StrictMono g)
    (p : ∀ i < n, g i = i) (m : n < g n) (i j : ℕ) :
    query (Q₀ h) (Q₀ k) (κ₀ i) = κ₀ j ↔
      (i < f n ∧ j = i) ∨ ∃ v, f v = i ∧ f (g v) = j := by
  have t (s : i < f n) := applied_low L h k p (kappa_strictMono S₀ (gen L) s)
  constructor
  · intro e
    rcases lt_or_ge i (f n) with l|l
    · exact .inl ⟨l,(kappa_strictMono S₀ (gen L)).injective (e.symm.trans (t l))⟩
    by_cases w : i ∈ Set.range f
    · obtain ⟨v,rfl⟩ := w
      exact .inr ⟨v,rfl,(kappa_strictMono S₀ (gen L)).injective ((hit L h k v).symm.trans e)⟩
    obtain ⟨v,t,u,d⟩ := Reindex.missing h l w
    obtain ⟨r,s⟩ := gap L h k (RealizeRestriction.rise k m t)
      (kappa_strictMono S₀ (gen L) u) (kappa_strictMono S₀ (gen L) d)
    exfalso
    exact ((kappa_strictMono S₀ (gen L)).lt_iff_lt.mp (r.trans_eq e)).not_ge
      (Nat.le_of_lt_succ ((kappa_strictMono S₀ (gen L)).lt_iff_lt.mp (e.symm.trans_lt s)))
  rintro (⟨u,rfl⟩|⟨v,rfl,rfl⟩)
  · exact t u
  exact hit L h k v

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.hit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.graph
