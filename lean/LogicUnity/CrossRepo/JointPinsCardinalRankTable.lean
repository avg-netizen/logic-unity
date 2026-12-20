import LogicUnity.CrossRepo.JointPinsCardinalRankLocal

/-!
# Finite-table equality determines the bounded membership relation

The universal row recursion of RealizeAbstractTables works also
for the stronger membership tests. Erasure at the top uses the
non-strict bound on the critical point of the left factor.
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
open Full Full.Limit Stages Stages.Hierarchy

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
variable {f g h : Space o → Space o}

open Proofs.III25
def Near (d : O) (a b : Ar) := Local d a.val b.val

theorem near_mul (v : IsSuccPrelimit d.val) (m : Strong a.val)
    (N : ℕ) (high : d ≤ (B).crit (num B a N))
    (p q : ℕ) (ap : 0 < p) (aN : p ≤ N) (bp : 0 < q) (bN : q ≤ N) :
    Near d ((B).app (num B a p) (num B a q)) (num B a (value N p q)) := by
  rcases aN.eq_or_lt with eq|lt
  · subst p
    rw [(value_source N).top bp bN]
    exact local_drop v (m.term _) high _
  cases q with
  | zero => contradiction
  | succ q =>
    by_cases bz : q = 0
    · subst q
      rw [(value_source N).first ap lt,RealizeAbstractTables.succ B a ap,RealizeAbstractTables.one]
      exact Local.refl
    have pos : 0 < q := Nat.pos_of_ne_zero bz
    have bl : q < N := bN
    obtain ⟨u,t,g⟩ := value_range ap lt.le pos bl.le
    rw [RealizeAbstractTables.succ B a pos,(B).ld,(value_source N).next ap lt pos bl,
      ← RealizeAbstractTables.succ B a ap]
    have h := near_mul v m N high p q ap lt.le pos bl.le
    refine Local.trans (local_right v (Strong.dot (m.term _) (m.term _))
      (m.term _) h (num B a (p+1))) ?_
    exact near_mul v m N high _ _ u t (by omega) lt
termination_by (N - p, q)
decreasing_by
  · omega
  · have := g lt
    omega

theorem near_table (m : Strong a.val) (n : ℕ) (t : LTerm) :
    Near (gamma B a n) (applied a t) (num B a (evalL n t)) := by
  have v : IsSuccPrelimit (gamma B a n).val := Strong.prelimit (a:=applied a (dyadic n)) (m.term (dyadic n))
  induction t with
  | gen => exact Local.refl
  | dot x y ix iy =>
    refine Local.trans ?_ (near_mul v m (2^n) le_rfl _ _
      (evalL_range n x).1 (evalL_range n x).2 (evalL_range n y).1 (evalL_range n y).2)
    exact Local.trans (local_right v (m.term x) (m.term _) ix (applied a y))
      (local_left v (m.term _) iy)

theorem near_equal (m : Strong a.val) (n : ℕ) {x y : LTerm} (e : evalL n x = evalL n y) :
    Local (gamma B a n) (applied a x).val (applied a y).val := by
  have t := near_table m n x
  rw [e] at t
  exact Local.trans t (Local.symm (near_table m n y))

end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.near_mul
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.near_table
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.near_equal
