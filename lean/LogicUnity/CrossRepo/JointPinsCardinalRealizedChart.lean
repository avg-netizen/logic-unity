import LogicUnity.CrossRepo.JointPinsCardinalViewRestriction

/-!
# A common chart for the full completed algebra

The arrow correspondence is onto. The position correspondence
is allowed to mark just one copy of the dyadic slots in a larger
carrier. It respects all actions and all critical positions.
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

variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {B : EmbeddingAlgebra.{u,v} X}
variable {C : ComposeLaws B} {z : B.A} {p : ℕ → X} {w₀ : Active L ≃ B.A}

structure Chart (L : Leveled) (B : EmbeddingAlgebra X) (C : ComposeLaws B) (z : B.A)
    (p : ℕ → X) (w : Active L ≃ B.A) : Prop where
  strict : StrictMono p
  root : w (gen L) = z
  app : ∀ a b, w (applyActive a b) = B.app (w a) (w b)
  comp : ∀ a b, w (RealizeClosedShifts.compose a b) = C.comp (w a) (w b)
  crit : ∀ a, p (cut a) = B.crit (w a)
  act : ∀ (a : Active L) i, p (a.val i) = B.act (w a) (p i)

variable (t : Chart L B C z p w₀)
include t

theorem map_term (u : LTerm) : w₀ (term S₀ (gen L) u) = term B z u := by
  induction u with
  | gen => exact t.root
  | dot a b h k =>
    rw [term,term]
    exact (t.app _ _).trans (congrArg₂ B.app h k)

theorem map_word (n : ℕ) : w₀ (uWord S₀ (gen L) n) = uWord B z n := by
  rw [←u_eval,←u_eval,map_term t]

theorem map_axis (n : ℕ) : p (kappa S₀ (gen L) n) = kappa B z n := by
  rw [←crit_uWord,←crit_uWord]
  exact (t.crit _).trans (congrArg B.crit (map_word t n))

theorem act_word (i n : ℕ) :
    p ((S₀).act (uWord S₀ (gen L) i) n) = B.act (uWord B z i) (p n) := by
  rw [← map_word t i]
  exact t.act _ _

end Realization

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.map_term
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.map_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.map_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.act_word
