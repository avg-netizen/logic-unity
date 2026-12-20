import LogicUnity.CrossRepo.JointPinsWellorderMinimum

/-!
# A countable local comparison criterion

The single-step condition consists of order and two upper bounds.
Only the sets of available points grow through the iteration.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}


namespace Bounds
variable {f : ℕ → α → α}


def Fits (f : ℕ → α → α) (A : Set α) (t : α → α) :=
  StrictMonoOn t A ∧ (∀ a ∈ A, t (f 0 a) ≤ a) ∧
    ∀ i a, a ∈ A → t (f (i+1) a) ≤ f i (t a)

def Solvable (f : ℕ → α → α) :=
  ∀ A : Set α, A.Countable → ∃ t, Fits f A t

open RootCover (SmallSet)

namespace Solvable
variable (h : Solvable f)

def close (f : ℕ → α → α) (A : SmallSet α) : SmallSet α :=
  ⟨⋃ l : List ℕ, (fun a => l.foldr f a) '' A.val,
   Set.countable_iUnion fun _ => A.prop.image _⟩

omit [LinearOrder α] in
theorem inside {A : SmallSet α} {a : α} (v : a ∈ A.val) : a ∈ (close f A).val :=
  Set.mem_iUnion.mpr ⟨[],a,v,rfl⟩

omit [LinearOrder α] in
theorem more {A : SmallSet α} {a : α} (i : ℕ) (v : a ∈ (close f A).val) :
    f i a ∈ (close f A).val := by
  obtain ⟨l,b,u,rfl⟩ := Set.mem_iUnion.mp v
  exact Set.mem_iUnion.mpr ⟨i::l,b,u,rfl⟩

noncomputable def key (h : Solvable f) (A : SmallSet α) := (h A.val A.prop).choose

theorem key_spec (A : SmallSet α) : Fits f A.val (h.key A) :=
  (h A.val A.prop).choose_spec

noncomputable def expand {ι : Type} [Countable ι] (h : Solvable f) (g : ℕ ↪o α)
    (u : ι → SmallSet α) : SmallSet α :=
  close f ⟨Set.range g ∪ ⋃ i, h.key (u i) '' (u i).val,
    (Set.countable_range _).union (Set.countable_iUnion (fun i => (u i).prop.image _))⟩

variable [WellFoundedLT X] [Countable X] (g : ℕ ↪o α)

noncomputable def stage (h : Solvable f) (g : ℕ ↪o α) : X → SmallSet α :=
  (wellFounded_lt (α:=X)).fix (fun x r => h.expand g (fun y : Set.Iio x => r y.val y.prop))

theorem stage_eq (x : X) :
    h.stage g x = h.expand g (fun y : Set.Iio x => h.stage g y.val) := by
  unfold stage
  rw [WellFounded.fix_eq]

theorem stored (x : X) (n : ℕ) : g n ∈ (h.stage g x).val := by
  rw [h.stage_eq]
  exact inside (.inl (Set.mem_range_self n))

theorem extend (l : x < y) {a : α} (u : a ∈ (h.stage g x).val) :
    h.key (h.stage g x) a ∈ (h.stage g y).val := by
  rw [h.stage_eq g y]
  exact inside (.inr (Set.mem_iUnion.mpr ⟨⟨x,l⟩,a,u,rfl⟩))

noncomputable def iteration (h : Solvable f) (g : ℕ ↪o α)
    (s : ∀ i n, g (step z i n) ≤ f i (g n)) (X : Type) [LinearOrder X]
    [WellFoundedLT X] [Countable X] : Iteration z X f where
  seed := g
  dom := fun x => (h.stage g x).val
  old := fun x => h.key (h.stage g x)
  start := s
  ready := h.stored g
  enter := by intro x y l a u; exact h.extend g l u
  closed := by
    intro x i a u
    rw [h.stage_eq] at u ⊢
    exact more i u
  strict := fun x => (h.key_spec _).1
  absorb := fun x {_} u => (h.key_spec (h.stage g x)).2.1 _ u
  shift := fun x i {_} u => (h.key_spec (h.stage g x)).2.2 i _ u

include h in
theorem test [WellFoundedLT α] (s : ∀ i n, g (step z i n) ≤ f i (g n)) : CountableTest z :=
  fun X _ _ _ => (h.iteration g s X).wellFounded

end Solvable

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Solvable.iteration
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Solvable.test
