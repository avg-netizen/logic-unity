import LogicUnity.CrossRepo.JointPinsCardinalRankExact

/-!
# Naturality of represented order types under rank application

A rank embedding acts on the ordinal represented by the left
factor's test of a right operand. The target test has translated
level and operand. A higher critical point supplies a common bound
and is itself translated by application.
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

theorem natural (af : Strong a.val) (lf : Strong l.val)
    (u : d < firstMove l) (b : Ar) (e : measureOf d b.val = before i) :
    measureOf (Horizon.index a d) (dot a b).val = before (Horizon.index a i) := by
  have w : i < firstMove l := before_strict.lt_iff_lt.mp
    (e.symm.trans_lt (Strong.small (a:=l) lf u b.val))
  obtain ⟨c,t⟩ := Horizon.code b d
  have x := (exact_iff (Strong.prelimit (a:=l) lf) u w t).mpr e
  have v := Strong.prelimit (a:=dot a l) (Strong.dot af lf)
  rw [first_dot] at v
  exact (exact_iff v (index_strict a u) (index_strict a w)
    (represented a b d c t)).mp (exact_move af x)

theorem lower (af : Strong a.val) (v : IsSuccPrelimit d.val) :
    before d ≤ measureOf d a.val := by
  let q : Set.Iio d → ReprSet d a.val :=
    fun x => ⟨_,Strong.image_mem (a:=a) af v x.prop⟩
  apply Ordinal.type_le_iff'.mpr
  refine ⟨RelEmbedding.ofMonotone q ?_⟩
  exact fun _ _ h => index_strict a h

theorem score_bounds (af : Strong a.val) (n : ℕ) (t : LTerm) :
    before (gamma B a n) ≤ score a (dyadic n) t ∧
      score a (dyadic n) t < before (gamma B a (n+1)) :=
  ⟨lower (a:=applied a t) (af.term _)
    (Strong.prelimit (a:=applied a (dyadic n)) (af.term _)),
    Strong.small (a:=applied a (dyadic (n+1))) (af.term _)
      (RealizeAbstractTables.strict B a (Nat.lt_succ_self n)) _⟩

theorem score_move (af : Strong a.val) (L : Leveled) (n : ℕ) (t u : LTerm)
    (e : score a (dyadic n) t = before i) :
    score a (dyadic (action L u n)) (.dot u t) = before (Horizon.index (applied a u) i) := by
  have h := natural (a:=applied a u) (l:=applied a (dyadic (n+1))) (af.term _) (af.term _)
    (RealizeAbstractTables.strict B a (Nat.lt_succ_self n)) (applied a t) e
  have w : Horizon.index (applied a u) (gamma B a n) = gamma B a (action L u n) :=
    RealizeAbstractTables.acts B a L u n
  rw [w] at h
  exact h

end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.natural
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.score_bounds
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.score_move
