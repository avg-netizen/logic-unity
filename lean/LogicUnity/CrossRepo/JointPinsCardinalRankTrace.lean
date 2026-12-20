import LogicUnity.CrossRepo.JointPinsCardinalRankRecords

/-!
# Application carries bounded membership tests

A relation recording membership in the outputs of a bounded code
moves to one recording membership in the outputs of the product.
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

def Graph (D r c : Space o) := Records D r (fun x y => objMem y (read c x))

theorem graph_form {ι : Type} (d e p : ι) :
    Form (o:=o) (J:=Unit) (fun v _ => Graph (v d) (v e) (v p)) := by
  unfold Graph Records
  apply Form.allObj
  apply Form.allObj
  apply Form.allObj
  apply Form.imp (Form.member _ _)
  apply Form.imp (Form.member _ _)
  apply Form.imp (Form.ordered _ _ _)
  apply Form.iff (Form.member _ _)
  have t {α : Type} (i j k : α) :
      Form (o:=o) (J:=Unit) (fun v _ => objMem (v k) (read (v i) (v j))) := by
    have s : Form (o:=o) (J:=Unit)
        (fun v _ => ∃ z, read (v i) (v j) = z ∧ objMem (v k) z) := by
      apply Form.exObj
      exact Form.conj (Form.value _ _ _) (Form.member _ _)
    exact s.congr fun _ _ => by simp
  exact t _ _ _

theorem graph (k : (horizon ho).Represents i c f) :
    Graph (V i) r c ↔ Records (V i) r (fun x y => objMem y (f x)) := by
  unfold Graph Records
  have u (x : Space o) (t : objMem x (V i)) : read c x = f x := k x t
  constructor <;> intro b x y w l m p <;> simpa only [u x l] using b x y w l m p

theorem move (t : Strong a.val)
    (m : Records (V i) r (fun x y => objMem y (b.val x))) :
    Records (V (Horizon.index a i)) (a.val r)
      (fun x y => objMem y ((dot a b).val x)) := by
  obtain ⟨c,k⟩ := Horizon.code b i
  apply (graph (represented a b i c k)).mp
  rw [show levels o (Horizon.index a i) = a.val (levels o i) from point_index a i]
  exact (t.form (graph_form (0 : Fin 3) 1 2) ![levels o i,r,c]).mp ((graph k).mpr m)

theorem inspect (t : Strong a.val)
    (m : Records (V i) r (fun x y => objMem y (b.val x)))
    (p : objMem x (V i)) (q : objMem y (V i)) :
    objMem (couple ho x y) (a.val r) ↔ objMem y ((dot a b).val x) :=
  move t m _ _ _ (raise p (index_strict a).le_apply) (raise q (index_strict a).le_apply) rfl

end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.graph_form
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.move
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.inspect
