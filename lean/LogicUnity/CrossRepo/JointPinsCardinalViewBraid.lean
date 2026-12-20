import LogicUnity.CrossRepo.JointPinsCardinalViewApplication

/-!
# The adjacent product decomposition on both sides at once

The same iterated application expressions preserve the slot
composite and the rank composite. The first critical slot can
be made as high as desired.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v w

namespace Ground
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy

namespace Rank
open ZFSet Ordinal Order Horizon
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "A" => universeAlgebra ho
local notation "B" => Horizon.algebra (horizon ho)
variable {a b l : (horizon ho).Arrow}
variable {i j k d : Set.Iio o} {x y c r : Space o}

namespace Completion
open RealizeDyadicSlots RealizeDyadicApplication Filter
variable (z : (universeAlgebra ho).A)
local notation "γ" => gamma B z.val
local notation "P" => position z.val z.prop
local notation "W" => applied z.val
variable {L : Leveled} {s t : LTerm} {p q n m : ℕ}
variable {e r' : ℕ → LTerm} {f g : ℕ → ℕ} {F G : Space o → Space o}

variable (u v : Active L)
local notation "S₁" => RealizeClosedShifts.system L
local notation "C₁" => RealizeClosedShifts.compositions L
local notation "C₂" => universeComp ho

open AppSourceSupply (pair pair_comp pair_growth lt_act_of_crit_le)

theorem braid (n : ℕ) :
    (C₂).comp (arrow z (AppSourceSupply.pair S₁ u v n).1)
      (arrow z (AppSourceSupply.pair S₁ u v n).2) =
    (C₂).comp (arrow z u) (arrow z v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let p := (AppSourceSupply.pair S₁ u v n).1
    let q := (AppSourceSupply.pair S₁ u v n).2
    change (C₂).comp (arrow z ((S₁).app ((S₁).app p q) p))
      (arrow z ((S₁).app p q)) = _
    rw [application,application,←(universeLaws ho).braid,←(universeLaws ho).braid]
    exact ih

def PairTo (n : ℕ) :=
  ∃ p q : Active L, n ≤ cut p ∧
    (∀ i, p.val (q.val i) = u.val (v.val i)) ∧
    (C₂).comp (arrow z p) (arrow z q) = (C₂).comp (arrow z u) (arrow z v)

theorem ordered (h : cut v < cut u) (n : ℕ) : PairTo z u v n :=
  ⟨(AppSourceSupply.pair S₁ u v n).1,(AppSourceSupply.pair S₁ u v n).2,
    (pair_growth S₁ (a:=u) (b:=v) h n).2.2,pair_comp S₁ u v n,braid z u v n⟩

theorem pair_to (n : ℕ) : PairTo z u v n := by
  rcases lt_or_ge (cut v) (cut u) with h|h
  · exact ordered z u v h n
  have w : (S₁).crit u < (S₁).crit ((S₁).app u v) := by
    rw [(S₁).crit_app]
    exact h.trans_lt (lt_act_of_crit_le S₁ u h)
  obtain ⟨p,q,s,r,d⟩ := ordered z ((S₁).app u v) u w n
  refine ⟨p,q,s,fun i => (r i).trans ((S₁).act_app u v i),?_⟩
  rw [d,application,←(universeLaws ho).braid]

end Completion
end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.braid
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.ordered
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.pair_to
