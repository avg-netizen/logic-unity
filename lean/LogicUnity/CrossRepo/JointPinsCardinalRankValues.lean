import LogicUnity.CrossRepo.JointPinsCardinalRankNatural

/-!
# The dyadic block lies in its true critical interval

The least slot is the critical ordinal itself. The common upper
bound is strict by separation of adjacent critical levels.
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

theorem read_below (p : objMem x (V i)) (q : objMem y (V i)) :
    objMem (read x y) (V i) := by
  rcases (Hierarchy.read_iff x y _).mp rfl with t|t
  · have h : ZFSet.pair y.val (read x y).val ∈ x.val := t.1
    have v := rank_lt_of_mem h
    rw [ZFSet.pair,rank_pair,rank_singleton,rank_pair] at v
    have r : (read x y).val.rank ≤ max (succ y.val.rank) (succ (read x y).val.rank) :=
      (le_succ _).trans (le_max_right ..)
    exact rank_lt.mpr ((r.trans ((le_succ _).trans (le_max_right ..))).trans_lt
      (v.trans (rank_lt.mp p)))
  rw [←t.2]
  exact q

theorem measure_self (m : Strong a.val) :
    measureOf (firstMove a) a.val = before (firstMove a) := by
  refine le_antisymm ?_ (lower m (Strong.prelimit (a:=a) m))
  have v (p : ReprSet (firstMove a) a.val) : p.val < firstMove a := by
    obtain ⟨x,y,l,z,t⟩ := p.prop
    rw [Strong.below_obj (a:=a) m l] at t
    exact level_lt.mp (t ▸ read_below l z)
  let u : ReprSet (firstMove a) a.val → Set.Iio (firstMove a) := fun p => ⟨p.val,v p⟩
  exact Ordinal.type_le_iff'.mpr ⟨RelEmbedding.ofMonotone u (fun _ _ h => h)⟩

variable (a : Horizon.Arrow (horizon ho)) (m : Strong a.val)

theorem score_exists (n : ℕ) (t : LTerm) (h : Strong a.val) :
    ∃ i : O, score a (dyadic n) t = before i := by
  obtain ⟨i,_,e⟩ := internal (score_bounds (a:=a) h n t).2
  exact ⟨i,e⟩

noncomputable def address (n : ℕ) (t : LTerm) := (score_exists a n t m).choose

theorem read_address (n : ℕ) (t : LTerm) :
    score a (dyadic n) t = before (address a m n t) :=
  (score_exists a n t m).choose_spec

theorem address_bounds (n : ℕ) (t : LTerm) :
    gamma B a n ≤ address a m n t ∧ address a m n t < gamma B a (n+1) := by
  have h := score_bounds (a:=a) m n t
  rw [read_address a m] at h
  exact ⟨before_strict.le_iff_le.mp h.1,before_strict.lt_iff_lt.mp h.2⟩

theorem address_top (n : ℕ) : address a m n (dyadic n) = gamma B a n :=
  before_strict.injective ((read_address a m n (dyadic n)).symm.trans
    (measure_self (a:=applied a (dyadic n)) (m.term _)))

theorem address_order (n : ℕ) (t u : LTerm) :
    address a m n u ≤ address a m n t ↔ evalL n t ≤ evalL n u := by
  rw [← before_strict.le_iff_le,← read_address,← read_address]
  exact score_order (a:=a) m n t u

end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.read_below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.measure_self
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.score_exists
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.read_address
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.address_bounds
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.address_top
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.address_order
