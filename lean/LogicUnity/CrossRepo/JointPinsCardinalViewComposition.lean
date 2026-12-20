import LogicUnity.CrossRepo.JointPinsCardinalViewBraid

/-!
# Composition on the completed algebra is concrete composition

At a chosen input, move the leading factor past both the tested
slot output and the actual object output. The second factor then
computes both outputs by itself.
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

theorem high_object (x : Space o) : ∃ n, objMem x (V (P n)) := by
  obtain ⟨n,h⟩ := region z x
  exact ⟨start n,by rw [position_start]; exact h⟩

theorem composition :
    arrow z ((C₁).comp u v) = (C₂).comp (arrow z u) (arrow z v) := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  let y := ((C₂).comp (arrow z u) (arrow z v)).val.val x
  obtain ⟨n,t⟩ := region z x
  obtain ⟨i,d⟩ := high_object z y
  let a := mark n .gen
  obtain ⟨p,q,k,r,h⟩ := pair_to z u v (max i (u.val (v.val a)+1))
  have s : u.val (v.val a) = q.val a :=
    p.prop.1.mono.injective (((first_cut p).1 _ ((le_max_right _ _).trans k)).trans
      (r a).symm)
  have c : (arrow z p).val.val y = y :=
    arrow_fixed z p (raise d ((position_strict z.val z.prop).monotone
      ((le_max_left ..).trans k)))
  have l : (arrow z q).val.val x = y := by
    apply (asEmbedding ho (arrow z p)).injective
    change ((C₂).comp (arrow z p) (arrow z q)).val.val x = (arrow z p).val.val y
    rw [h,c]
  exact (same_cut z (represents z ((C₁).comp u v).prop.1)
    (represents z q.prop.1) s x t).trans l

theorem extend_comp (t : RealizeClosedShifts.Closed L f) (w : RealizeClosedShifts.Closed L g) :
    extend z (t.comp w) = extend z t ∘ extend z w := by
  by_cases e : f = id
  · subst f
    rw [show extend z t = id from identity z L]
    rfl
  by_cases d : g = id
  · subst g
    rw [show extend z w = id from identity z L]
    rfl
  exact congrArg (fun h : Self ho => h.val.val)
    (composition z (L:=L) ⟨f,t,e⟩ ⟨g,w,d⟩)

end Completion
end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.high_object
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.composition
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.extend_comp
