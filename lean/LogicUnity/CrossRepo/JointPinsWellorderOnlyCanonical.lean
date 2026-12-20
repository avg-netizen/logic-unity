import LogicUnity.CrossRepo.JointPinsWellorderAllNames

/-!
# A single family of comparison problems suffices

Use the initial segments of the first uncountable ordinal as support
sets. Only the canonical strict order and shifts of the critical
names occur. No conditions on other countable systems are needed.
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

open ShiftIteration

variable (z)
local notation "Pt" => Position z X
local notation "E" => earlier (X := X) z
local notation "K" => exposeOld (X := X) z
local notation "T" => canonical z X
local notation "place" => Diagram.put (levels z X)


theorem small_before (x : X) [Countable (Set.Iio x)] : (E x).Countable := by
  let e : Set.Iio x ↪o X := OrderEmbedding.ofStrictMono Subtype.val (fun _ _ l => l)
  let k : State (Set.Iio x) → Pt :=
    fun p => place (map e p).1 (map e p).2
  refine (Set.countable_range k).mono ?_
  rintro _ ⟨F,n,w,rfl⟩
  obtain ⟨b,v⟩ := in_image e (F,n) (fun y t => ⟨⟨y,w y t⟩,rfl⟩)
  exact ⟨b,by simp only [k,v]⟩

theorem Solvable.diagonal (h : Solvable f) (small : ∀ x : X, Countable (Set.Iio x)) :
    Diagonal z f X := by
  intro x p u a v
  haveI := small x
  let S : RootCover.SmallSet α := ⟨p '' E x,(small_before z x).image p⟩
  let B := Solvable.close f S
  obtain ⟨t,m,w,r⟩ := h B.val B.prop
  have l {b : Pt} (q : b ∈ E x) : p b ∈ B.val := Solvable.inside ⟨b,q,rfl⟩
  refine ⟨t ∘ p,⟨fun _ q _ d k => m (l q) (l d) (u.1 q d k),?_⟩,?_⟩
  · intro i b q
    exact (m.monotoneOn (l (before_closed z x (i+1) q)) (Solvable.more _ (l q))
      (u.2 _ b q)).trans (r _ _ (l q))
  exact (m.monotoneOn (l (before_closed z x 0 v)) (Solvable.more 0 (l v))
    (u.2 _ a v)).trans (w _ (l v))

open Ordinal Cardinal

theorem small_initial (x : FirstUncountable) : Countable (Set.Iio x) := by
  have h : #(Set.Iio x) < ℵ₁ := (lt_omega_iff_card_lt (o := 1)).mp (typein_lt_self x)
  exact le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp h) |>.to_subtype

variable [WellFoundedLT α] (B : EmbeddingAlgebra.{v,w} α) (J : B.A) (L : Leveled)

def CanonicalTest :=
  Diagonal (D := initial L) (root L) (actions B J) FirstUncountable

theorem CanonicalTest.critical (h : CanonicalTest B J L) : Critical := by
  let g := OrderEmbedding.ofStrictMono (gamma B J) (RealizeAbstractTables.strict B J)
  haveI := first_uncountable
  refine ⟨L,(one_order _ FirstUncountable).mpr (Diagonal.wellFounded _ h g ?_)⟩
  intro i n
  change gamma B J (step (D := initial L) (root L) i n) ≤ B.act (uWord B J i) (gamma B J n)
  rw [Full.moves L,read_critical]

theorem CanonicalTest.tables (h : CanonicalTest B J L) : Tables :=
  critical_tables.mp (h.critical B J L)

def OneFamily : Prop :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (J : B.A) (L : Leveled), CanonicalTest B J L

theorem critical_family : Critical ↔ OneFamily := by
  constructor
  · intro h
    obtain ⟨α,l,w,B,J,c⟩ := critical_iff.mp h
    exact ⟨α,l,w,B,J,leveled_of_F c.total,c.diagonal _ small_initial⟩
  rintro ⟨α,l,w,B,J,L,h⟩
  exact h.critical B J L

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Solvable.diagonal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.CanonicalTest.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.CanonicalTest.tables
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.critical_family
