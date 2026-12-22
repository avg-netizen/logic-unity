import LogicUnity.CrossRepo.JointPinsWellorderExtensionStep
import LogicUnity.CrossRepo.JointPinsCardinalRankIntertwine

/-!
# Reading critical points and table entries in one final iterate
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
open Bounds Windows Terms
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)
local notation "act" => Bounds.actions A z
variable {a b d p q x y : Set.Iio o} {i k n : ℕ}
variable {f g : Set.Iio o → Set.Iio o} {R : Set.Iio o → Set.Iio o → Prop}
universe v w
variable {α : Type v} [LinearOrder α] {β : Type w} [LinearOrder β]
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
variable {c r : Space o} {u : (horizon ho).Arrow} {b₀ : α}
open AppDyadicCritical
open RealizeQiUniversality (initial root)
open RealizeClosedShifts RealizeAbstractTables
universe s
variable {X : Type} [LinearOrder X]
variable {Y : X → Type w} [∀ x, LinearOrder (Y x)]
variable {z} {P : LevelLeg ho α} {L : Leveled}
variable {B : EmbeddingAlgebra.{0,s} ℕ} {J : B.A}

/-- A family of successor squares in one final model. Later pre-step
images contain the earlier post-step images. -/
structure LevelCone (z : (universeAlgebra ho).A) (P : LevelLeg ho α) {X : Type}
    [LinearOrder X] (Y : X → Type w) [∀ x, LinearOrder (Y x)] where
  step : ∀ x, StepLeg z P (Y x)
  later : ∀ x y, x < y → Set.range (step x).post ⊆ Set.range (step y).pre

namespace LevelCone

variable (C : LevelCone z P Y)

noncomputable def iteration (J : B.A) (g : ℕ ↪o O)
    (t : ∀ i n, g (Limit.step J i n) = (U) i (g n)) : ShiftIteration J X α where
  seed := g.trans P.point
  f i := P.action (D i).val
  dom x := Set.range (C.step x).pre
  old x := (C.step x).old
  start := fun i n => (P.intertwine (D i).val (g n)).trans
    (congrArg P.point (t i n).symm)
  ready := fun x n => (C.step x).ready (g n)
  enter := by
    rintro x y l _ ⟨a,rfl⟩
    rw [(C.step x).old_pre]
    exact C.later x y l (Set.mem_range_self a)
  strict := fun x => (C.step x).strict
  absorb := by
    rintro x _ ⟨a,rfl⟩
    rw [uWord]
    exact (C.step x).absorb a
  shift := by
    rintro x i _ ⟨a,rfl⟩
    rw [(C.step x).old_pre]
    exact (C.step x).step i a

noncomputable def criticalIteration (L : Leveled) :
    ShiftIteration («D»:=initial L) (root L) X α :=
  C.iteration (B:=initial L) (root L)
    (OrderEmbedding.ofStrictMono _ (RealizeAbstractTables.strict A z)) (by
      intro i n
      change RealizeAbstractTables.gamma A z (@Limit.step (initial L) (root L) i n) =
        (A).act (D i) (RealizeAbstractTables.gamma A z n)
      rw [Full.moves L,Limit.read_critical])

open CardinalGap.Ground.Segment.Rank in
noncomputable def tableIteration (L : Leveled) :
    ShiftIteration («D»:=system L) (gen L) X α :=
  C.iteration (B:=system L) (gen L)
    (OrderEmbedding.ofStrictMono _ (position_strict z.val z.prop)) (slot_step z L)

include C in
theorem comparisons [WellFoundedLT α] (L : Leveled) :
    WellFounded (@Limit.Less X _ (initial L) (root L)) ∧
    WellFounded (@Limit.Less X _ (system L) (gen L)) :=
  ⟨(C.criticalIteration L).wellFounded,(C.tableIteration L).wellFounded⟩

include C in
theorem tests [WellFoundedLT α] [WellFoundedLT X] [Uncountable X] :
    Critical ∧ Tables := by
  let L := leveled_of_F (Strong.total (a:=z.val) z.prop)
  have h := C.comparisons L
  exact ⟨⟨L,(one_order («D»:=initial L) (root L) X).mpr h.1⟩,
    ⟨L,(one_order («D»:=system L) (gen L) X).mpr h.2⟩⟩

end LevelCone

#print axioms LevelCone.iteration
#print axioms LevelCone.criticalIteration
#print axioms LevelCone.tableIteration
#print axioms LevelCone.comparisons
#print axioms LevelCone.tests

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
