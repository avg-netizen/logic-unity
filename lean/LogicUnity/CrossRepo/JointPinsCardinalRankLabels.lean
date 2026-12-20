import LogicUnity.CrossRepo.JointPinsCardinalRankScore

/-!
# Coding upper bounds on represented order type

An internal assertion that a code admits increasing labels below
a target is equivalent to an external bound on the order type.
The existence direction uses only room below a common limit.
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

noncomputable def before (i : O) := Ordinal.type (α:=Set.Iio i) (· < ·)

theorem before_strict : StrictMono (before (o:=o)) := by
  intro i j h
  rw [before,before,type_Iio_lt,type_Iio_lt]
  exact (typein_lt_typein _).mpr h

def Bounded (L : Universe o) (D c t : Space o) := ∃ r, LowerLabels L D c r t

theorem bounded_of_le (g : IsSuccPrelimit k.val) (u : d < k) (l : i < k)
    (m : (horizon ho).Represents d c f) (e : measureOf d f ≤ before i) :
    Bounded (hierarchy o) (V d) c (V i) := by
  letI := Sample.small d f
  obtain ⟨w⟩ := Ordinal.type_le_iff'.mp e
  let z : ReprSet d f → O := fun t => (w t).val
  have b (t) : z t < i := (w t).prop
  have r : StrictMono z := fun _ _ h => w.map_rel_iff.mpr h
  obtain ⟨j,v,a⟩ := Hierarchy.room u g
  obtain ⟨s,_,p⟩ := piece_code a l g (Sample.input ho)
    (fun x : Sample d f => levels o (z x.name))
    (fun x => pair_mem ho x.arg.prop x.val.prop v) (fun x => level_lt.mpr (b x.name))
    (fun x y h => congrArg (fun t => levels o (z t)) (x.agree ho y h))
  refine ⟨s,?_,?_⟩
  · intro x y v t
    obtain ⟨j,rfl⟩ := in_hierarchy.mp v
    obtain ⟨q,_,rfl⟩ := t.label m p
    exact ⟨in_hierarchy.mpr ⟨_,rfl⟩,level_lt.mpr (b q)⟩
  intro x y x' y' v v' t t' h
  obtain ⟨j,rfl⟩ := in_hierarchy.mp v
  obtain ⟨j',rfl⟩ := in_hierarchy.mp v'
  obtain ⟨q,rfl,rfl⟩ := t.label m p
  obtain ⟨q',rfl,rfl⟩ := t'.label m p
  exact level_lt.mpr (r (show q < q' from level_lt.mp h))

theorem label_exists (m : (horizon ho).Represents d c f)
    (r : Space o) (p : ReprSet d f) : ∃ y, Entry (V d) c r (V p.val) y := by
  obtain ⟨x,y,l,z,e⟩ := p.prop
  exact ⟨read r (couple ho x y),x,y,f x,couple ho x y,l,z,m _ l,e,rfl,rfl⟩

theorem le_of_bounded (m : (horizon ho).Represents d c f)
    (e : Bounded (hierarchy o) (V d) c (V i)) : measureOf d f ≤ before i := by
  obtain ⟨r,u,v⟩ := e
  have b (p : ReprSet d f) : ∃ j : Set.Iio i, Entry (V d) c r (V p.val) (V j.val) := by
    obtain ⟨y,t⟩ := label_exists m r p
    obtain ⟨h,l⟩ := u _ _ (in_hierarchy.mpr ⟨_,rfl⟩) t
    obtain ⟨j,rfl⟩ := in_hierarchy.mp h
    exact ⟨⟨j,level_lt.mp l⟩,t⟩
  choose z h using b
  apply Ordinal.type_le_iff'.mpr
  refine ⟨RelEmbedding.ofMonotone z ?_⟩
  intro p q t
  exact level_lt.mp (v _ _ _ _ (in_hierarchy.mpr ⟨_,rfl⟩)
    (in_hierarchy.mpr ⟨_,rfl⟩) (h p) (h q) (level_lt.mpr t))

end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.before_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.bounded_of_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.label_exists
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.le_of_bounded
