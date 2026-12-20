import LogicUnity.CrossRepo.JointPinsCardinalViewArrow

/-!
# The four-query product is genuine rank application

Given a test object, code the right operand on one covering cut.
All sufficiently late right approximants admit this same code,
and all sufficiently late left approximants agree on that code.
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

theorem evaluate (b : Ar) (p : (horizon ho).Represents i c a.val)
    (t : objMem x (V i)) :
    Hierarchy.read (b.val c) x = (Horizon.dot b a).val x :=
  represented b a i c p x (raise t (index_strict b).le_apply)

theorem product_limit (l : OnObjects z e a.val) (r : Uniform z r' b.val) :
    OnObjects z (fun k => .dot (e k) (r' k)) (Horizon.dot a b).val := by
  intro x
  obtain ⟨n,w⟩ := region z x
  obtain ⟨c,t⟩ := Horizon.code b (γ n)
  filter_upwards [l c,r n] with k h m
  have g : (horizon ho).Represents (γ n) c (W (r' k)).val :=
    fun y b => (t y b).trans (m y b)
  exact (evaluate a t w).symm.trans
    ((congrArg (fun y => Hierarchy.read y x) h).trans (evaluate (W (e k)) g w))

theorem application :
    arrow z ((S₁).app u v) = (A).app (arrow z u) (arrow z v) := by
  obtain ⟨e,t,w⟩ := represents z u.prop.1
  obtain ⟨r,h,m⟩ := represents z v.prop.1
  apply Subtype.ext
  apply Subtype.ext
  exact same_objects z (represents z ((S₁).app u v).prop.1)
    ⟨_,t.product h,product_limit z (a:=(arrow z u).val) (b:=(arrow z v).val)
      w ((uniform_iff z L).mpr m)⟩

theorem generator (L : Leveled) : arrow z (gen L) = z :=
  Subtype.ext (Subtype.ext (extends_word z L .gen))

theorem term_lift (L : Leveled) (t : LTerm) :
    arrow z (term S₁ (gen L) t) = term A z t := by
  induction t with
  | gen => exact generator z L
  | dot t v h k =>
    rw [term,application,h,k]
    rfl

end Completion
end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.evaluate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.product_limit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.application
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.generator
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.term_lift
