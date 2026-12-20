import LogicUnity.CrossRepo.JointPinsCardinalRelabelProject

/-!
# A bounded formula for application of arbitrary reindexings

To compute below the image of the next iterate it suffices to
truncate the right operand at the current index and the left at
its right-hand image. Both replacements are finite translations.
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

theorem factor_right (h : StrictMono f) (k : StrictMono g)
    (p : ∀ j ≤ g n, f j = j) :
    f ∘ g = initial g n ∘ remainder (f ∘ g) n := by
  have m (j) (t : j ≤ n) : (f ∘ g) j = g j := p _ (k.monotone t)
  have e : initial (f ∘ g) n = initial g n := by
    funext j
    by_cases w : j < n
    · exact (initial_on (h.comp k) w.le).trans ((m _ w.le).trans (initial_on k w.le).symm)
    rw [initial_after _ _ (not_lt.mp w),initial_after _ _ (not_lt.mp w),m n le_rfl]
  exact (Reindex.factor (h.comp k) n).trans (congrArg (· ∘ remainder (f ∘ g) n) e)

theorem prune (h : StrictMono f) (k : StrictMono g) (m : n < g n)
    (b : i < κ₀ (f (n+1))) :
    query (Q₀ h) (Q₀ k) i =
      query (Q₀ (initial_mono h (g n))) (Q₀ (initial_mono k n)) i := by
  let p := remainder_mono h (g n)
  let a := initial_mono h (g n)
  let v := initial_mono k n
  let q := remainder_mono (p.comp k) n
  have d : query (Q₀ p) (Q₀ k) ∘ Q₀ p = Q₀ v ∘ Q₀ q := by
    rw [(closed L p).square (closed L k),←compose L p k,←compose L v q]
    exact (faithful L _ _).mpr (factor_right p k (fun _ t => remainder_on h t))
  have e : Q₀ h = Q₀ a ∘ Q₀ p :=
    ((faithful L h (a.comp p)).mpr (Reindex.factor h (g n))).trans (compose L a p)
  have u : i < κ₀ (initial f (g n) (n+1)) := by
    rw [initial_on h (show n+1 ≤ g n from m)]
    exact b
  rw [e,(closed L a).comp_left (closed L p) (closed L k)]
  exact through L a ((closed L p).product (closed L k)) (closed L v) p q
    (fun _ t => remainder_on h (t.le.trans m)) (fun _ t => remainder_on (p.comp k)
      (Nat.le_of_lt_succ t)) d u

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.factor_right
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.prune
