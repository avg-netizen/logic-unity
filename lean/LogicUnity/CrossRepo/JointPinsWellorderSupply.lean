import LogicUnity.CrossRepo.JointPinsWellorderTotal

/-!
# Choosing square roots one stage at a time

The domain needed at a countable stage consists of the initial critical
points and the preimages built at earlier stages. It remains countable
at every limit, so the covering property alone supplies the next root.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

variable [WellFoundedLT α] {B : EmbeddingAlgebra.{v,w} α}
variable {J g : B.A}

namespace RootCover

noncomputable def pull (B : EmbeddingAlgebra α) (g : B.A) : α → α :=
  Function.extend (B.act g) id id

theorem pull_act (g : B.A) (a : α) : pull B g (B.act g a) = a :=
  (B.act_strictMono g).injective.extend_apply id id a

theorem pull_strict (g : B.A) : StrictMonoOn (pull B g) (Set.range (B.act g)) := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
  rw [pull_act,pull_act]
  exact (B.act_strictMono _).lt_iff_lt.mp h

theorem pull_shift (r : B.app g g = J) (i : ℕ) {a : α}
    (h : a ∈ Set.range (B.act g)) :
    B.act (uWord B J i) (pull B g a) = pull B g (B.act (uWord B J (i+1)) a) := by
  obtain ⟨b,rfl⟩ := h
  have u := interchange r i b
  dsimp only at u
  rw [pull_act,u,pull_act]

abbrev SmallSet (α : Type v) := {s : Set α // s.Countable}

variable (c : RootCover B J)

noncomputable def key (c : RootCover B J) (S : SmallSet α) : B.A := (c S.val S.prop).choose

theorem key_spec (S : SmallSet α) :
    B.app (c.key S) (c.key S) = J ∧ S.val ⊆ Set.range (B.act (c.key S)) :=
  (c S.val S.prop).choose_spec

noncomputable def enlarge {ι : Type} [Countable ι] (c : RootCover B J)
    (u : ι → SmallSet α) : SmallSet α :=
  ⟨Set.range (gamma B J) ∪ ⋃ i, pull B (c.key (u i)) '' (u i).val,
    (Set.countable_range _).union (Set.countable_iUnion (fun i => (u i).prop.image _))⟩

variable [WellFoundedLT X] [Countable X]

noncomputable def stage (c : RootCover B J) : X → SmallSet α :=
  (wellFounded_lt (α:=X)).fix (fun x r => c.enlarge (fun y : Set.Iio x => r y.val y.prop))

theorem stage_eq (x : X) :
    c.stage x = c.enlarge (fun y : Set.Iio x => c.stage y.val) := by
  unfold stage
  rw [WellFounded.fix_eq]

theorem stored (x : X) (n : ℕ) : gamma B J n ∈ (c.stage x).val := by
  rw [c.stage_eq]
  exact .inl (Set.mem_range_self n)

theorem extended (l : x < y) {a : α} (h : a ∈ (c.stage x).val) :
    pull B (c.key (c.stage x)) a ∈ (c.stage y).val := by
  rw [c.stage_eq y]
  exact .inr (Set.mem_iUnion.mpr ⟨⟨x,l⟩,a,h,rfl⟩)

noncomputable def iteration (c : RootCover B J) (L : Leveled) (X : Type) [LinearOrder X]
    [WellFoundedLT X] [Countable X] :
    ShiftIteration (D:=initial L) (root L) X α where
  seed := OrderEmbedding.ofStrictMono _ (strict B J)
  f := fun i => OrderEmbedding.ofStrictMono _ (B.act_strictMono (uWord B J i))
  dom := fun x => (c.stage x).val
  old := fun x => pull B (c.key (c.stage x))
  start := by
    intro i n
    change B.act (uWord B J i) (gamma B J n) = gamma B J (step (D:=initial L) (root L) i n)
    rw [Full.moves L,read_critical]
  ready := c.stored
  enter := by intro x y l a h; exact c.extended l h
  strict := fun x => (pull_strict _).mono (c.key_spec (c.stage x)).2
  absorb := by
    intro x a h
    have k := c.key_spec (c.stage x)
    change pull B (c.key (c.stage x)) (B.act (uWord B J 0) a) = a
    have u := common k.1 (k.2 h)
    dsimp only at u
    rw [u,pull_act]
  shift := by
    intro x i a h
    have k := c.key_spec (c.stage x)
    exact pull_shift k.1 i (k.2 h)

include c

theorem critical : Critical :=
  ⟨c.leveled,fun X _ _ _ => (c.iteration c.leveled X).wellFounded⟩

theorem tables : Tables := critical_tables.mp c.critical

end RootCover

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.stage_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.iteration
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.tables
