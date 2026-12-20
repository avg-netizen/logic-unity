import LogicUnity.CrossRepo.JointPinsCardinalRankRead

/-!
# The represented ordinal descends to each finite table

A name witnessing representation for one map is a name for
the second map. Using the same witnesses preserves strict order,
so comparing in both directions identifies the order types.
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

theorem measure_le (v : IsSuccPrelimit d.val) (af : Strong a.val)
    (bf : Strong b.val) (m : Local d a.val b.val) :
    measureOf d a.val ≤ measureOf d b.val := by
  have w (p : ReprSet d a.val) :
      ∃ x y, objMem x (V d) ∧ objMem y (V d) ∧ read (a.val x) y = V p.val := p.prop
  choose x y hx hy e using w
  choose z s using fun p => read_level v af bf m (hy p) (e p)
  let u : ReprSet d a.val → ReprSet d b.val :=
    fun p => ⟨z p,x p,y p,hx p,hy p,s p⟩
  apply Ordinal.type_le_iff'.mpr
  refine ⟨RelEmbedding.ofMonotone u ?_⟩
  intro p q t
  change z p < z q
  apply lt_of_not_ge
  intro h
  exact t.not_ge ((check_levels (e q) (e p)).mp
    ((compare v af bf m _ _ (hy q) (hy p)).mpr ((check_levels (s q) (s p)).mpr h)))

theorem measure_eq (v : IsSuccPrelimit d.val) (af : Strong a.val)
    (bf : Strong b.val) (m : Local d a.val b.val) :
    measureOf d a.val = measureOf d b.val :=
  le_antisymm (measure_le v af bf m) (measure_le v bf af m.symm)

theorem score_eq (m : Strong a.val) (n : ℕ) {t u : LTerm} (e : evalL n t = evalL n u) :
    score a (dyadic n) t = score a (dyadic n) u :=
  measure_eq (Strong.prelimit (a:=applied a (dyadic n)) (m.term _))
    (m.term t) (m.term u) (near_equal m n e)

end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.measure_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.measure_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.score_eq
