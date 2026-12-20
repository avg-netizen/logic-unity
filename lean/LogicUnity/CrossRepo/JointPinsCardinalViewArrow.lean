import LogicUnity.CrossRepo.JointPinsCardinalViewClosure

/-!
# Critical points and every slot action survive completion

Active maps extend to strong moving arrows. An approximating
word eventually has the same critical slot, so it fixes each
object below the corresponding actual ordinal.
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

theorem identity (L : Leveled) : extend z (RealizeClosedShifts.unit L) = id := by
  have m : Approximable z id := by
    intro n
    exact ⟨dyadic n,fun _ h =>
      (Strong.below_obj (a:=W (dyadic n)) (Strong.term z.prop _) h).symm⟩
  obtain ⟨f,t⟩ := (rank_iff z L).mp m
  have e : f = id := funext fun i => level_injective z (read z t i).symm
  subst f
  exact same_objects z (represents z _) t

theorem nontrivial (u : Active L) : MovesObject (Strong.embedding (elementary z u.prop.1)) := by
  by_contra p
  apply u.prop.2
  apply (faithful z u.prop.1 (RealizeClosedShifts.unit L)).mp
  rw [identity]
  exact funext fun x => Classical.byContradiction fun e => p ⟨x,e⟩

noncomputable def arrow (u : Active L) : (A).A :=
  Hierarchy.generator ho (Strong.embedding (elementary z u.prop.1)) (nontrivial z u)

theorem arrow_injective : Function.Injective (arrow z (L:=L)) := by
  intro u v e
  exact Subtype.ext ((faithful z u.prop.1 v.prop.1).mp
    (congrArg (fun w : Self ho => w.val.val) e))

theorem arrow_act (p : ℕ) :
    (A).act (arrow z u) (P p) = P (u.val p) :=
  (levels o).injective ((point_index (arrow z u).val _).trans (read z (represents z u.prop.1) p))

theorem arrow_fixed (h : objMem x (V (P (cut u)))) :
    (arrow z u).val.val x = x := by
  obtain ⟨e,d,w⟩ := represents z u.prop.1
  obtain ⟨n,t,m⟩ := ((d.first (first_cut u)).and (w x)).exists
  rw [←t,position_crit z.val z.prop L] at h
  exact m.trans (Strong.below_obj (a:=W (e n)) (Strong.term z.prop _) h)

theorem arrow_crit : (A).crit (arrow z u) = P (cut u) := by
  rcases lt_trichotomy ((A).crit (arrow z u)) (P (cut u)) with h|h|h
  · exact (Strong.change (a:=(arrow z u).val) (arrow z u).prop
      (arrow_fixed z u (level_lt.mpr h))).elim
  · exact h
  have e := (A).crit_fix (arrow z u) _ h
  rw [arrow_act] at e
  exact ((position_strict z.val z.prop (first_cut u).2).ne' e).elim

end Completion
end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.identity
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.nontrivial
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.arrow_injective
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.arrow_act
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.arrow_fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.arrow_crit
