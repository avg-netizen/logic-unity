import LogicUnity.CrossRepo.JointPinsCardinalRelabelActual

/-!
# Distinct application words inducing the same omission on every orbit point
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

variable {X : Type u} [LinearOrder X] [WellFoundedLT X]
variable (B : EmbeddingAlgebra.{u,v} X) (z : B.A)
local notation "κ" => kappa B z
local notation "U" => fun n => B.act (uWord B z n)

local notation "J" => uWord B z

def middle (n : ℕ) := B.app (J (n+1)) (J n)

def hidden (n : ℕ) := B.app (middle B z n) (J (n+1))

theorem middle_low (n : ℕ) : B.act (middle B z n) (κ n) = κ (n+2) := by
  have e := B.act_app (J (n+1)) (J n) (κ n)
  rw [orbit_shift,if_pos (Nat.lt_succ_self n),orbit_shift,if_neg (lt_irrefl n),
    orbit_shift,if_neg (lt_irrefl _)] at e
  exact e

theorem middle_high (d : n+2 ≤ i) :
    B.act (middle B z n) (κ i) = κ (i+1) := by
  let j := i-1
  have y : n+1 ≤ j := by unfold j; omega
  have e := B.act_app (J (n+1)) (J n) (κ j)
  rw [orbit_shift,if_neg (not_lt.mpr y),orbit_shift,if_neg (not_lt.mpr ((Nat.le_succ _).trans y)),
    orbit_shift,if_neg (not_lt.mpr (y.trans (Nat.le_succ _))),show j+1=i by unfold j;omega] at e
  exact e

theorem hidden_crit (n : ℕ) :
    κ (n+2) < B.crit (hidden B z n) ∧ B.crit (hidden B z n) < κ (n+3) := by
  rw [hidden,B.crit_app,crit_uWord]
  exact ⟨(middle_low B z n).symm.trans_lt (B.act_strictMono _ (kappa_lt_succ B z n)),
    (B.act_strictMono _ (kappa_lt_succ B z _)).trans_eq (middle_high B z le_rfl)⟩

theorem hidden_axis (n i : ℕ) :
    B.act (hidden B z n) (κ i) = κ (skipAt (n+3) i) := by
  unfold skipAt
  split
  next l =>
    exact B.crit_fix _ _ (((kappa_strictMono B z).monotone
      (Nat.le_of_lt_succ l)).trans_lt (hidden_crit B z n).1)
  next l =>
    let j := i-1
    have d : n+2 ≤ j := by unfold j; omega
    have e := B.act_app (middle B z n) (J (n+1)) (κ j)
    rw [middle_high B z d,orbit_shift,if_neg (not_lt.mpr ((Nat.le_succ _).trans d)),
      middle_high B z (i:=j+1) (d.trans (Nat.le_succ _)),show j+1=i by unfold j;omega] at e
    exact e

theorem hidden_moves (n : ℕ) :
    B.act (J (n+3)) (B.crit (hidden B z n)) < B.act (hidden B z n) (B.crit (hidden B z n)) := by
  rw [B.crit_fix _ _ (by rw [crit_uWord]; exact (hidden_crit B z n).2)]
  exact B.crit_lt _

theorem same_orbit (n : ℕ) :
    (∀ i, B.act (hidden B z n) (κ i) = B.act (J (n+3)) (κ i)) ∧
      B.act (hidden B z n) ≠ B.act (J (n+3)) :=
  ⟨fun i => (hidden_axis B z n i).trans (orbit_shift z (n+3) i).symm,
    fun p => (hidden_moves B z n).ne' (congrFun p _)⟩

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.middle_low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.middle_high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.hidden_crit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.hidden_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.hidden_moves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.same_orbit
