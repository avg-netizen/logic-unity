import LogicUnity.CrossRepo.JointPinsCardinalRankLabels

/-!
# The exact order type is visible over a bounded code

The test asks for increasing labels into the proposed bound
and rejects every smaller bound. Its first-order formulation
works even at a limit value and is preserved by strong maps.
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
variable {f g h : Space o → Space o}

def Exact (L : Universe o) (D c t : Space o) :=
  Bounded L D c t ∧ ∀ w, Hierarchy.belongs L w → objMem w t → ¬ Bounded L D c w

theorem bounded_form {ι : Type} (l m n : ι) :
    Form (o:=o) (fun v (L : Unit → Universe o) => Bounded (L ()) (v l) (v m) (v n)) := by
  unfold Bounded
  apply Form.exObj
  exact Form.lowerLabels _ _ _ _ _

theorem exact_form {ι : Type} (l m n : ι) :
    Form (o:=o) (fun v (L : Unit → Universe o) => Exact (L ()) (v l) (v m) (v n)) := by
  unfold Exact
  apply Form.conj (bounded_form _ _ _)
  apply Form.allObj
  apply Form.imp (Form.hold _ _)
  apply Form.imp (Form.member _ _)
  exact Form.neg (bounded_form _ _ _)

theorem internal {p : Ordinal.{u+1}} (t : p < before i) :
    ∃ j : O, j < i ∧ p = before j := by
  rw [before,type_Iio_lt] at t
  obtain ⟨j,h⟩ := (typein (α:=Set.Iio o) (· < ·)).mem_range_of_rel t
  exact ⟨j,(typein_lt_typein _).mp (h.trans_lt t),by rw [before,type_Iio_lt,h]⟩

theorem exact_iff (g : IsSuccPrelimit k.val) (u : d < k) (l : i < k)
    (m : (horizon ho).Represents d c f) :
    Exact (hierarchy o) (V d) c (V i) ↔ measureOf d f = before i := by
  constructor
  · rintro ⟨t,v⟩
    refine (le_of_bounded m t).eq_or_lt.elim id ?_
    intro h
    obtain ⟨j,w,e⟩ := internal h
    exact (v _ (in_hierarchy.mpr ⟨j,rfl⟩) (level_lt.mpr w)
      (bounded_of_le g u (w.trans l) m e.le)).elim
  intro h
  refine ⟨bounded_of_le g u l m h.le,?_⟩
  intro w t z b
  obtain ⟨j,rfl⟩ := in_hierarchy.mp t
  exact (before_strict (level_lt.mp z)).not_ge (h.ge.trans (le_of_bounded m b))

theorem exact_move (m : Strong a.val) (p : Exact (hierarchy o) (V d) c (V i)) :
    Exact (hierarchy o) (V (Horizon.index a d)) (a.val c) (V (Horizon.index a i)) := by
  have w (k : O) : V (Horizon.index a k) = a.val (V k) := point_index a k
  rw [w,w]
  exact (m.form (exact_form (0 : Fin 3) 1 2) ![V d,c,V i]).mp p

end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.bounded_form
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.exact_form
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.internal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.exact_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.exact_move
