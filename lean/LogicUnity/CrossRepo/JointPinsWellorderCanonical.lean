import LogicUnity.CrossRepo.JointPinsWellorderOld

/-!
# The canonical continuous iteration

The construction and its continuity require no prior well-foundedness.
Hence a possibly noncontinuous well-ordered iteration exists exactly
when the canonical continuous iteration is well ordered.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

namespace ShiftIteration

variable (z)
local notation "P" => Position z X
local notation "vPut" => (Diagram.put (levels z X))
local notation "vSend" => (Diagram.send (levels z X))

noncomputable def canonical (X : Type) [LinearOrder X] :
    ShiftIteration z X (Position z X) where
  seed := OrderEmbedding.ofStrictMono _ (level_strict z ∅)
  f := face z
  dom := earlier z
  old := exposeOld z
  start := by
    intro i n
    change face z i ((levels z X).put ∅ n) = (levels z X).put ∅ _
    rw [face_put,Finset.card_empty,Nat.zero_add]
  ready := fun _ n => ⟨∅,n,by simp,rfl⟩
  enter := by
    rintro x y l _ ⟨F,n,w,rfl⟩
    refine ⟨insert x F,n,?_,(old_put z w n).symm⟩
    intro a h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact l
    exact (w _ h).trans l
  strict := old_strict z
  absorb := by
    rintro x _ ⟨F,n,w,rfl⟩
    rw [face_put,old_put z w,Nat.add_zero,← max_pos w]
    exact jump_put (points z) (max_fresh w) _
  shift := by
    rintro x i _ ⟨F,n,w,rfl⟩
    rw [old_put z w,face_put,face_put,old_put z w,
      Finset.card_insert_of_notMem (max_fresh w),Nat.add_right_comm F.card 1 i,Nat.add_assoc]

theorem split_source (F : Finset X) (n : ℕ) :
    vPut F n ∈ Set.range (canonical z X).seed ∨
      ∃ y ∈ F, ∃ b ∈ earlier z y, exposeOld z y b = vPut F n := by
  induction F using Finset.induction_on_max with
  | empty => exact .inl ⟨n,rfl⟩
  | insert y F w _ =>
    exact .inr ⟨y,Finset.mem_insert_self ..,vPut F n,⟨F,n,w,rfl⟩,old_put z w _⟩

theorem continuous (X : Type) [LinearOrder X] : (canonical z X).Continuous := by
  constructor
  · intro x a
    constructor
    · rintro ⟨F,n,w,rfl⟩
      rcases split_source z F n with h|⟨y,u,b,p,e⟩
      · exact .inl h
      exact .inr ⟨y,w y u,b,p,e⟩
    rintro (⟨n,rfl⟩|⟨y,l,b,p,rfl⟩)
    · exact (canonical z X).ready _ _
    exact (canonical z X).enter l p
  intro a
  obtain ⟨F,n,rfl⟩ := (levels z X).full a
  rcases split_source z F n with h|⟨y,_,b,p,e⟩
  · exact .inl h
  exact .inr ⟨y,b,p,e⟩

theorem read_put (F : Finset X) (n : ℕ) : (canonical z X).read F n = vPut F n := by
  induction F using Finset.induction_on_max with
  | empty => exact (canonical z X).nil n
  | insert x F w ih =>
    rw [append _ w,ih]
    exact old_put z w _

def Iterable (X : Type) [LinearOrder X] : Prop :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α), Nonempty (ShiftIteration z X α)

theorem iterable_iff (X : Type) [LinearOrder X] :
    Iterable z X ↔ WellFounded (Less (X:=X) z) := by
  constructor
  · rintro ⟨α,l,w,⟨T⟩⟩
    exact T.wellFounded
  intro h
  exact ⟨Position z X,pointOrder z,(precise z).mpr h,⟨canonical z X⟩⟩

theorem continuous_iff (X : Type) [LinearOrder X] :
    Iterable z X ↔ ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
      (T : ShiftIteration z X α), T.Continuous := by
  refine ⟨fun h => ?_,?_⟩
  · exact ⟨Position z X,pointOrder z,(precise z).mpr ((iterable_iff z X).mp h),
      canonical z X,continuous z X⟩
  rintro ⟨α,l,w,T,_⟩
  exact ⟨α,l,w,⟨T⟩⟩

end ShiftIteration

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.canonical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.continuous
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.read_put
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.iterable_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.continuous_iff
