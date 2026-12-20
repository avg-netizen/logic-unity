import LogicUnity.CrossRepo.JointPinsFullLimitInsert

/-!
# Transport to a common finite set

Inserting a point already present has no effect. Transport along
inclusions is strictly increasing in each fiber, and successive
enlargements reduce to a single union.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type v} [LinearOrder X] {Y : Type*} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}


noncomputable def grow (F : Finset X) (t : State X) : State X := F.toList.foldl (add z) t

@[simp] theorem empty (t : State X) : grow z ∅ t = t := by simp [grow]

theorem move_across (F : Finset X) (a : X) (t : State X) :
    grow z F (add z t a) = add z (grow z F t) a := by
  unfold grow
  induction F.toList generalizing t with
  | nil => rfl
  | cons b L ih => rw [List.foldl_cons,List.foldl_cons,commute,ih]

theorem insert_new (h : a ∉ F) (t : State X) :
    grow z (insert a F) t = add z (grow z F t) a := by
  rw [←move_across]
  exact List.Perm.foldl_eq' (f:=add z) (Finset.toList_insert h)
    (fun a _ b _ t => commute z t a b) _

theorem support (F : Finset X) (t : State X) : (grow z F t).1 = F ∪ t.1 := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F h ih => rw [insert_new z h,mem_add,ih,Finset.insert_union]

theorem included (h : F ⊆ t.1) : grow z F t = t := by
  induction F using Finset.induction_on with
  | empty => exact empty _ _
  | @insert a F u ih =>
    rw [insert_new z u,ih (Finset.subset_insert _ _ |>.trans h)]
    exact if_pos (h (Finset.mem_insert_self ..))

theorem insert_any (a : X) (F : Finset X) (t : State X) :
    grow z (insert a F) t = add z (grow z F t) a := by
  by_cases h : a ∈ F
  · rw [Finset.insert_eq_of_mem h]
    have q : a ∈ (grow z F t).1 := by rw [support];exact Finset.mem_union_left _ h
    exact (if_pos q).symm
  exact insert_new z h _

theorem union (F G : Finset X) (t : State X) :
    grow z (F ∪ G) t = grow z F (grow z G t) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F _ ih => rw [Finset.insert_union,insert_any,insert_any,ih]

theorem twice (h : F ⊆ G) (t : State X) : grow z G (grow z F t) = grow z G t := by
  rw [←union,Finset.union_eq_left.mpr h]

theorem redundant (h : a ∈ G) (t : State X) : grow z G (add z t a) = grow z G t := by
  rw [move_across,←insert_any,Finset.insert_eq_of_mem h]

theorem one_mono (F : Finset X) (a : X) : StrictMono fun n => (add z (F,n) a).2 := by
  by_cases h : a ∈ F
  · exact fun _ _ l => by simp only [present z h];exact l
  exact fun _ _ l => by simp only [fresh z h];exact increasing z _ l

theorem mono (F G : Finset X) : StrictMono fun n => (grow z G (F,n)).2 := by
  induction G using Finset.induction_on with
  | empty => exact fun _ _ l => by simp only [empty];exact l
  | insert a G h ih =>
    intro i j l
    have w := one_mono z (G ∪ F) a (ih l)
    simp only [insert_new z h]
    rw [←show (grow z G (F,i)).1 = G ∪ F from support z G (F,i)] at w
    have k := support z G (F,j)
    have m := support z G (F,i)
    convert w using 1
    rw [m,←k]

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.move_across
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.included
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.union
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.twice
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.redundant
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.mono
