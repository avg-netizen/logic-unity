import LogicUnity.CrossRepo.JointPinsCardinalRankTable

/-!
# Local membership controls comparisons of represented ordinals

Use one formula testing that the first value is a level and
that the second is not strictly lower. The diagonal of this
relation detects valid names, and its complement detects
strict order between such names.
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

def Check (L : Universe o) (u v x y : Space o) :=
  Hierarchy.belongs L (read u x) ∧ ¬ objMem (read v y) (read u x)

theorem check_form {ι : Type} (p q i j : ι) :
    Form (o:=o) (fun v (L : Unit → Universe o) =>
      Check (L ()) (v p) (v q) (v i) (v j)) := by
  have t : Form (o:=o) (fun v (L : Unit → Universe o) =>
      ∃ a b, read (v p) (v i) = a ∧ read (v q) (v j) = b ∧
        Hierarchy.belongs (L ()) a ∧ ¬objMem b a) := by
    apply Form.exObj
    apply Form.exObj
    apply Form.conj (Form.value _ _ _)
    apply Form.conj (Form.value _ _ _)
    exact Form.conj (Form.hold _ _) (Form.neg (Form.member _ _))
  exact t.congr fun _ _ => by simp [Check]

theorem check_records {ι : Type} (p q i j : ι) :
    Form (o:=o) (fun v (L : Unit → Universe o) =>
      Records (v p) (v q) (Check (L ()) (v i) (v j))) := by
  unfold Records
  apply Form.allObj
  apply Form.allObj
  apply Form.allObj
  apply Form.imp (Form.member _ _)
  apply Form.imp (Form.member _ _)
  apply Form.imp (Form.ordered _ _ _)
  exact Form.iff (Form.member _ _) (check_form _ _ _ _)

variable {u v : Space o}

theorem read_pair (t : Strong a.val)
    (m : Records (V i) r (Check (hierarchy o) u v))
    (p : objMem x (V i)) (q : objMem y (V i)) :
    objMem (couple ho x y) (a.val r) ↔ Check (hierarchy o) (a.val u) (a.val v) x y := by
  have h : Records (V (Horizon.index a i)) (a.val r)
      (Check (hierarchy o) (a.val u) (a.val v)) := by
    rw [show levels o (Horizon.index a i) = a.val (levels o i) from point_index a i]
    exact (t.form (check_records (0 : Fin 4) 1 2 3) ![levels o i,r,u,v]).mp m
  exact h _ _ _ (raise p (index_strict a).le_apply) (raise q (index_strict a).le_apply) rfl

theorem compare (v₀ : IsSuccPrelimit d.val)
    (af : Strong a.val) (bf : Strong b.val) (m : Local d a.val b.val)
    (u v : Space o) (p : objMem x (V d)) (q : objMem y (V d)) :
    Check (hierarchy o) (a.val u) (a.val v) x y ↔
      Check (hierarchy o) (b.val u) (b.val v) x y := by
  obtain ⟨i,t,l,k⟩ := cover v₀ p q
  obtain ⟨r,n,h⟩ := records v₀ t (Check (hierarchy o) u v)
  exact (read_pair af h l k).symm.trans
    ((m _ _ n (pair_below ho p q v₀)).trans (read_pair bf h l k))

theorem check_levels (p : read u x = V i) (q : read v y = V j) :
    Check (hierarchy o) u v x y ↔ i ≤ j := by
  rw [Check,p,q,level_lt,not_lt,and_iff_right (in_hierarchy.mpr ⟨i,rfl⟩)]

theorem read_level (v₀ : IsSuccPrelimit d.val)
    (af : Strong a.val) (bf : Strong b.val) (m : Local d a.val b.val)
    (p : objMem x (V d)) (q : read (a.val u) x = V i) :
    ∃ j : O, read (b.val u) x = V j := by
  have h := (compare v₀ af bf m u u p p).mp ((check_levels q q).mpr le_rfl)
  obtain ⟨j,t⟩ := in_hierarchy.mp h.1
  exact ⟨j,t.symm⟩

end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.check_form
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.compare
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.check_levels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.read_level
