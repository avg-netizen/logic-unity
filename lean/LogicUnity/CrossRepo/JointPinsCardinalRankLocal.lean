import LogicUnity.CrossRepo.JointPinsCardinalRankTrace

/-!
# Local membership agreement is an application congruence

The left-hand factor needs to be strong. The right factor may be
any horizon arrow in the graph-transfer and high-erasure laws.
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
variable {a b l : (horizon ho).Arrow}
variable {i j k d : Set.Iio o} {x y c r : Space o}
variable {f g h : Space o → Space o}

theorem local_right (v : IsSuccPrelimit d.val)
    (af : Strong a.val) (bf : Strong b.val)
    (m : Local d a.val b.val) (l : Ar) :
    Local d (dot a l).val (dot b l).val := by
  intro x y s t
  obtain ⟨i,u,p,q⟩ := cover v s t
  obtain ⟨r,n,h⟩ := records v u (fun x y => objMem y (l.val x))
  exact (inspect af h p q).symm.trans
    ((m _ _ n (pair_below ho s t v)).trans (inspect bf h p q))

theorem local_left (v : IsSuccPrelimit d.val)
    (af : Strong a.val) (m : Local d b.val l.val) :
    Local d (dot a b).val (dot a l).val := by
  intro x y s t
  obtain ⟨i,u,p,q⟩ := cover v s t
  obtain ⟨r,_,h⟩ := records v u (fun x y => objMem y (b.val x))
  have h' : Records (V i) r (fun x y => objMem y (l.val x)) :=
    fun x y w e f z => (h x y w e f z).trans (m _ _ (raise e u.le) (raise f u.le))
  exact (inspect af h p q).symm.trans (inspect af h' p q)

theorem local_drop (v : IsSuccPrelimit d.val)
    (af : Strong a.val) (m : d ≤ firstMove a) (b : Ar) :
    Local d (dot a b).val b.val := by
  intro x y s t
  obtain ⟨i,u,p,q⟩ := cover v s t
  obtain ⟨r,n,h⟩ := records v u (fun x y => objMem y (b.val x))
  rw [←inspect af h p q,af.below_obj (raise n m)]
  exact h _ _ _ p q rfl

end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.local_right
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.local_left
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.local_drop
