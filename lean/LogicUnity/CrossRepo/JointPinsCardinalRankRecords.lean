import LogicUnity.CrossRepo.JointPinsCardinalFiniteRank

/-!
# Bounded binary relations and local agreement

At a limit level, any relation restricted to two smaller cuts has
a membership code strictly below the limit. This permits testing
a high output of a rank embedding using a low pair of arguments.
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
variable {a b l : Horizon.Arrow (horizon ho)}
variable {i j k d : Set.Iio o} {x y c r : Space o}
variable {f g h : Space o → Space o}

def Local (d : O) (f g : Space o → Space o) : Prop :=
  ∀ x y, objMem x (V d) → objMem y (V d) → (objMem y (f x) ↔ objMem y (g x))

theorem Local.refl : Local d f f := fun _ _ _ _ => Iff.rfl

theorem Local.symm (p : Local d f g) : Local d g f :=
  fun _ _ u v => (p _ _ u v).symm

theorem Local.trans (p : Local d f g) (q : Local d g h) : Local d f h :=
  fun _ _ u v => (p _ _ u v).trans (q _ _ u v)

theorem raise (m : objMem x (V i)) (q : i ≤ j) : objMem x (V j) :=
  rank_lt.mpr ((rank_lt.mp m).trans_le q)

theorem cover (v : IsSuccPrelimit d.val) (l : objMem x (V d)) (m : objMem y (V d)) :
    ∃ i : O, i < d ∧ objMem x (V i) ∧ objMem y (V i) := by
  have u := v.succ_lt (max_lt (rank_lt.mp l) (rank_lt.mp m))
  exact ⟨⟨_,u.trans d.prop⟩,u,rank_lt.mpr ((le_max_left ..).trans_lt (lt_succ _)),
    rank_lt.mpr ((le_max_right ..).trans_lt (lt_succ _))⟩

def Records (D r : Space o) (P : Space o → Space o → Prop) :=
  ∀ x y w, objMem x D → objMem y D → Ordered w x y → (objMem w r ↔ P x y)

theorem records (v : IsSuccPrelimit d.val) (t : i < d) (P : Space o → Space o → Prop) :
    ∃ r, objMem r (V d) ∧ Records (V i) r P := by
  let T := {p : Cut i × Cut i // P p.1.val p.2.val}
  let Q := ZFSet.range (fun p : T => ZFSet.pair p.val.1.val.val p.val.2.val.val)
  have e : Q.rank < d.val := by
    refine lt_of_le_of_lt (rank_le_iff.mpr ?_) (v.succ_lt (v.succ_lt (v.succ_lt t)))
    intro u b
    obtain ⟨p,rfl⟩ := mem_range.mp b
    exact (pair_bound (rank_lt.mp p.val.1.prop).le
      (rank_lt.mp p.val.2.prop).le).trans_lt (lt_succ _)
  refine ⟨⟨Q,mem_vonNeumann.mpr (e.trans d.prop)⟩,rank_lt.mpr e,?_⟩
  intro x y w l m h
  change w.val ∈ Q ↔ _
  rw [h]
  constructor
  · intro b
    obtain ⟨p,q⟩ := mem_range.mp b
    obtain ⟨t,u⟩ := pair_inj.mp q
    rw [← show p.val.1.val = x from Subtype.ext t,← show p.val.2.val = y from Subtype.ext u]
    exact p.prop
  exact fun p => mem_range.mpr ⟨⟨⟨⟨x,l⟩,⟨y,m⟩⟩,p⟩,rfl⟩

end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Local.trans
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.records
