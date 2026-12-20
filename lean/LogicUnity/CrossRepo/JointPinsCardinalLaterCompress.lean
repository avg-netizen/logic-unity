import LogicUnity.CrossRepo.JointPinsCardinalLaterSlots

/-!
# A faithful algebra with a prescribed initial critical enumeration

Keep exactly the block starts up to any finite level and all later
slots. The resulting faithful algebra has the same initial critical
indices as the algebra on the critical order.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace Later
variable {H F G K : Set (IterUlt M)} {x y : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))
local notation "R" => up M

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)

namespace Compact
open RealizeDyadicSlots RealizeDyadicApplication
variable {L : Leveled} {m : ℕ}


variable (L : Leveled) (m : ℕ)

noncomputable def send (a : Active L) (i : ℕ) := (stable (m:=m) a i).choose

noncomputable def pivot (a : Active L) := (critical (m:=m) a).choose

theorem eval (a : Active L) (i : ℕ) :
    pick m (send L m a i) = a.val (pick m i) := (stable a i).choose_spec

theorem point (a : Active L) : pick m (pivot L m a) = cut a := (critical a).choose_spec

noncomputable def algebra : EmbeddingAlgebra ℕ where
  A := Active L
  app := applyActive
  ld := (RealizeClosedShifts.system L).ld
  act := send L m
  crit := pivot L m
  act_strictMono a := by
    intro i j h
    apply (inc m).lt_iff_lt.mp
    rw [eval,eval]
    exact a.property.1.mono (inc _ h)
  crit_lt a := by
    apply (inc m).lt_iff_lt.mp
    rw [eval,point]
    exact (first_cut a).2
  crit_fix a i h := by
    apply (inc m).injective
    rw [eval]
    exact (first_cut a).1 _ ((inc m h).trans_eq (point L m a))
  crit_app a b := by
    apply (inc m).injective
    rw [eval,point,point]
    exact (RealizeClosedShifts.system L).crit_app a b
  act_app a b i := by
    apply (inc m).injective
    rw [eval,eval,eval,eval]
    exact (RealizeClosedShifts.system L).act_app a b _

noncomputable def operations : ComposeLaws (algebra L m) where
  comp := compose
  act_comp a b i := by
    change send L m (compose a b) i = send L m a (send L m b i)
    apply (inc m).injective
    rw [eval,eval,eval]
    rfl
  crit_comp a b := by
    change pivot L m (compose a b) = min (pivot L m a) (pivot L m b)
    apply (inc m).injective
    rw [(inc m).monotone.map_min,point,point,point]
    exact (compositions L).crit_comp a b

theorem laws : Laver (algebra L m) (operations L m) :=
  let w := RealizeQiUniversality.laws L
  ⟨w.assoc,w.left,w.right,w.braid⟩

theorem injective : Function.Injective (algebra L m).act := by
  intro a b h
  exact faith (m:=m) a b (fun i => (eval L m a i).symm.trans
    ((congrArg (pick m) (congrFun h i)).trans (eval _ _ _ _)))

theorem orbit (n : ℕ) :
    pick m (kappa (algebra L m) (gen L) n) =
      kappa (RealizeClosedShifts.system L) (gen L) n := by
  induction n with
  | zero => exact point _ _ _
  | succ n ih =>
    exact (eval L m _ _).trans (congrArg (gen L).val ih)

theorem initial_orbit (h : sig L (uL n) ≤ m) :
    kappa (algebra L m) (gen L) n = sig L (uL n) := by
  apply (inc m).injective
  rw [orbit,orbit_indices,early h]

end Compact
end Later
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.send
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.pivot
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.eval
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.point
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.algebra
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.operations
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.laws
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.injective
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.orbit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.initial_orbit
