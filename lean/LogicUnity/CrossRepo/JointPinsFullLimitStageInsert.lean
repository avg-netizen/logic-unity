import LogicUnity.CrossRepo.JointPinsFullLimitStageSystem

/-!
Simultaneous insertion on points and maps

The same induction applies to either sort. Only the diamond for two
insertions is required to make transport independent of their order.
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
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
namespace Stages
universe u₀ u₁ u₂ u₃
variable {P : Type u₀} {Q : Type u₁} {R : Type u₂} {T : Type u₃}

structure Insertion (P : Type u₀) where
  jump : ℕ → P → P
  diamond : ∀ {i j}, i ≤ j → ∀ p : P, jump (j+1) (jump i p) = jump i (jump j p)

namespace Insertion
variable (s : Insertion P) {t : Finset X × P}
def add (t : Finset X × P) (a : X) : Finset X × P :=
  if a ∈ t.1 then t else (insert a t.1,s.jump (pos t.1 a) t.2)

theorem present (h : a ∈ F) (n : P) : add s (F,n) a = (F,n) := if_pos h

theorem fresh (h : a ∉ F) (n : P) :
    add s (F,n) a = (insert a F,s.jump (pos F a) n) := if_neg h

theorem mem_add (t : Finset X × P) (a : X) : (add s t a).1 = insert a t.1 := by
  rw [add]
  split
  · exact (Finset.insert_eq_of_mem ‹_›).symm
  rfl

theorem commute_lt (l : a < b) (t : Finset X × P) :
    add s (add s t a) b = add s (add s t b) a := by
  rcases t with ⟨F,n⟩
  by_cases h : a ∈ F
  · rw [present s h]
    exact (if_pos (show a ∈ (add s (F,n) b).1 from by rw [mem_add];exact Finset.mem_insert_of_mem h)).symm
  by_cases k : b ∈ F
  · rw [present s k]
    exact if_pos (show b ∈ (add s (F,n) a).1 from by rw [mem_add];exact Finset.mem_insert_of_mem k)
  rw [fresh s h,fresh s k,fresh s (by simp [l.ne',k] : b ∉ insert a F),
    fresh s (by simp [l.ne,h] : a ∉ insert b F),pos_right h l,pos_left l.le,
    s.diamond (pos_mono F l.le),Finset.insert_comm]

theorem commute (t : Finset X × P) (a b : X) :
    add s (add s t a) b = add s (add s t b) a := by
  rcases lt_trichotomy a b with l|rfl|l
  · exact commute_lt s l _
  · rfl
  exact (commute_lt s l _).symm

noncomputable def grow (F : Finset X) (t : Finset X × P) : Finset X × P := F.toList.foldl (add s) t

@[simp] theorem empty (t : Finset X × P) : grow s ∅ t = t := by simp [grow]

theorem move_across (F : Finset X) (a : X) (t : Finset X × P) :
    grow s F (add s t a) = add s (grow s F t) a := by
  unfold grow
  induction F.toList generalizing t with
  | nil => rfl
  | cons b L ih => rw [List.foldl_cons,List.foldl_cons,commute,ih]

theorem insert_new (h : a ∉ F) (t : Finset X × P) :
    grow s (insert a F) t = add s (grow s F t) a := by
  rw [←move_across]
  exact List.Perm.foldl_eq' (f:=add s) (Finset.toList_insert h)
    (fun a _ b _ t => commute s t a b) _

theorem support (F : Finset X) (t : Finset X × P) : (grow s F t).1 = F ∪ t.1 := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F h ih => rw [insert_new s h,mem_add,ih,Finset.insert_union]

theorem included (h : F ⊆ t.1) : grow s F t = t := by
  induction F using Finset.induction_on with
  | empty => exact empty s _
  | @insert a F u ih =>
    rw [insert_new s u,ih (Finset.subset_insert _ _ |>.trans h)]
    exact if_pos (h (Finset.mem_insert_self ..))

theorem insert_any (a : X) (F : Finset X) (t : Finset X × P) :
    grow s (insert a F) t = add s (grow s F t) a := by
  by_cases h : a ∈ F
  · rw [Finset.insert_eq_of_mem h]
    have q : a ∈ (grow s F t).1 := by rw [support];exact Finset.mem_union_left _ h
    exact (if_pos q).symm
  exact insert_new s h _

theorem union (F G : Finset X) (t : Finset X × P) :
    grow s (F ∪ G) t = grow s F (grow s G t) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F _ ih => rw [Finset.insert_union,insert_any,insert_any,ih]

theorem twice (h : F ⊆ G) (t : Finset X × P) : grow s G (grow s F t) = grow s G t := by
  rw [←union,Finset.union_eq_left.mpr h]


theorem widen (l : F ⊆ G) (x : P) :
    grow s G (F,x) = (G,(grow s G (F,x)).2) :=
  Prod.ext ((support s _ _).trans (Finset.union_eq_left.mpr l)) rfl

noncomputable def diagram (X : Type) [LinearOrder X] : Diagram X P where
  send F G x := (s.grow G (F,x)).2
  self F x := congrArg Prod.snd (s.included (t:=(F,x)) (Finset.Subset.refl _))
  twice {F G K} h l x := by
    have q := congrArg Prod.snd (s.twice l (F,x))
    rw [s.widen h] at q
    exact q


end Insertion

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.commute
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.included
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.insert_any
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.twice
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.diagram
