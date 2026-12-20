import LogicUnity.CrossRepo.JointPinsCardinalRelabelGap

/-!
# A translating tail acts on every subsequent omission

Each outer skip moves the indicated inner index forward. The
identity and empty word belong to the closed family, so no
nontriviality hypotheses are needed.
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

local notation "u₀" => Full.Limit.step (D:=S₀) (gen L)

theorem step_closed (i : ℕ) : RealizeClosedShifts.Closed L (u₀ i) := by
  rw [read_slot]
  exact RealizeClosedShifts.word _ _

theorem step_step (p : i ≤ j) : query (u₀ i) (u₀ j) = u₀ (j+1) :=
  congrArg (S₀).act (Products.Abstract.jj (gen L) (B:=S₀) p)

theorem across_step {f : ℕ → ℕ} {m : ℕ} (h : StrictMono f)
    (t : ∀ j ≥ n, f j = j+m) (p : n ≤ i) :
    query (Q₀ h) (u₀ i) = u₀ (f i) := by
  induction m generalizing f with
  | zero =>
    have e := RealizeRestriction.eventual_id h t
    subst f
    rw [unit,(step_closed L i).unit_left]
    rfl
  | succ m ih =>
    obtain ⟨j,g,k,d,rfl⟩ := RealizeRestriction.peel h t
    have b : j ≤ g i := by
      by_contra! w
      have e := t i p
      rw [Function.comp_apply,RealizeRestriction.skip,if_pos w] at e
      have := d i p
      omega
    change query (Q₀ ((skipAt_mono j).comp k)) _ = u₀ (skipAt j (g i))
    rw [compose L (skipAt_mono j) k,(closed L _).comp_left (closed L k) (step_closed L i),
      ih k d,omit_slot,step_step L b,skipAt,if_neg b.not_gt]

theorem across_word (h : StrictMono f) (t : ∀ j ≥ n, f j = j+m)
    (b : ∀ i ∈ l, n ≤ i) :
    query (Q₀ h) (path S₀ (gen L) l) = path S₀ (gen L) (l.map f) := by
  induction l with
  | nil => exact (closed L h).unit_right
  | cons i l ih =>
    change query (Q₀ h) (u₀ i ∘ path S₀ (gen L) l) = _
    rw [(closed L h).comp_right (step_closed L i) (path_closed L l),
      across_step L h t (b i List.mem_cons_self),ih (fun _ w => b _ (List.mem_cons_of_mem _ w))]
    rfl

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.step_closed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.step_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.across_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.across_word
