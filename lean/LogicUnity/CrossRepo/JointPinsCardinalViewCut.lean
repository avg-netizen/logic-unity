import LogicUnity.CrossRepo.JointPinsCardinalFiniteFaithful

/-!
# One terminal slot determines a whole rank cut

Equal terminal images give both the target cut and agreement
of the projected table through that cut. Local membership and
extensionality then give equality on every lower object.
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

def Same (n : ℕ) (F G : Space o → Space o) : Prop :=
  ∀ x, objMem x (V (γ n)) → F x = G x

theorem region (x : Space o) : ∃ n, objMem x (V (γ n)) := by
  obtain ⟨n,h⟩ := chart_cofinal z ⟨x.val.rank,mem_vonNeumann.mp x.prop⟩
  change x.val.rank < (firstMove (term A z (dyadic n)).val).val at h
  rw [underlying] at h
  exact ⟨n,rank_lt.mpr h⟩

theorem local_eq (a b : Horizon.Arrow (horizon ho))
    (v : Local i a.val b.val) (p : objMem x (V i))
    (t : objMem (a.val x) (V i)) (u : objMem (b.val x) (V i)) : a.val x = b.val x := by
  apply obj_ext
  intro y
  by_cases l : objMem y (V i)
  · exact v _ _ p l
  exact iff_of_false (fun w => l (rank_lt.mpr ((rank_lt_of_mem w).trans (rank_lt.mp t))))
    (fun w => l (rank_lt.mpr ((rank_lt_of_mem w).trans (rank_lt.mp u))))

theorem word_below (L : Leveled) (t : LTerm) (u : objMem x (V (γ n))) :
    objMem ((W t).val x) (V (γ (action L t n))) := by
  have w : V (γ (action L t n)) = (W t).val (V (γ n)) := by
    rw [←RealizeAbstractTables.acts B z.val L]
    exact point_index (W t) _
  rw [w]
  exact (Horizon.Logical.member (W t).prop.1 _ _).mp u

theorem cut_of_last (w : RealizeDyadicSlots.move L s (mark n .gen) =
    RealizeDyadicSlots.move L t (mark n .gen)) : Same z n (W s).val (W t).val := by
  obtain ⟨u,v⟩ := read_last L w
  intro x h
  have r := word_below z L t h
  rw [←u] at r
  exact local_eq (W s) (W t) (near_equal z.prop _ (v _ le_rfl))
    (raise h ((RealizeAbstractTables.strict B z.val).monotone (action_mono L s |>.id_le _)))
    (word_below z L s h) r

end Completion
end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.region
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.local_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.word_below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.cut_of_last
