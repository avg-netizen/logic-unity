import LogicUnity.CrossRepo.JointPinsCardinalRelabelReindex

/-!
# Application below a critical iterate by cancellation

A factor fixing an initial prefix is invisible after application
up to the translated critical bound. A braid equation can therefore
be cancelled there, without any rank embedding hypothesis.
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

theorem applied_low (h : StrictMono f) (k : StrictMono g)
    (d : ∀ i < n, g i = i) (b : i < κ₀ (f n)) :
    query (Q₀ h) (Q₀ k) i = i := by
  by_cases p : g = id
  · subst g
    rw [unit,(closed L h).unit_right]
    rfl
  have v : κ₀ n ≤ cut (arrow L k p) := by
    by_contra! t
    exact (first_cut (arrow L k p)).2.ne' (walk_fix S₀ (gen L) (covers L) k d t)
  have e := (closed L h).first_product (closed L k) (first_cut (arrow L k p))
  exact e.1 _ (b.trans_le ((acts L h n).ge.trans ((closed L h).mono.monotone v)))

theorem through (h : StrictMono f) {u v : ℕ → ℕ}
    (r : RealizeClosedShifts.Closed L u) (s : RealizeClosedShifts.Closed L v)
    {a b : ℕ → ℕ} (p : StrictMono a) (q : StrictMono b)
    (m : ∀ j < n, a j = j) (l : ∀ j < n, b j = j)
    (d : u ∘ Q₀ p = v ∘ Q₀ q) (e : i < κ₀ (f n)) :
    query (Q₀ h) u i = query (Q₀ h) v i := by
  have t := congrArg (fun w => query (Q₀ h) w) d
  change query _ (u ∘ Q₀ p) = query _ (v ∘ Q₀ q) at t
  rw [(closed L h).comp_right r (closed L p),(closed L h).comp_right s (closed L q)] at t
  have w := congrFun t i
  rw [Function.comp_apply,Function.comp_apply,applied_low L h p m e,applied_low L h q l e] at w
  exact w

theorem truncate_right (h : StrictMono f) (k : StrictMono g) (b : i < κ₀ (f (n+1))) :
    query (Q₀ h) (Q₀ k) i = query (Q₀ h) (Q₀ (initial_mono k n)) i := by
  have e : Q₀ k = Q₀ (initial_mono k n) ∘ Q₀ (remainder_mono k n) :=
    ((faithful L k ((initial_mono k n).comp (remainder_mono k n))).mpr (Reindex.factor k n)).trans
      (compose L _ _)
  rw [e,(closed L h).comp_right (closed L (initial_mono k n)) (closed L (remainder_mono k n)),
    Function.comp_apply,applied_low L h (remainder_mono k n)
      (fun _ t => remainder_on k (Nat.le_of_lt_succ t)) b]

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.applied_low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.through
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.truncate_right
