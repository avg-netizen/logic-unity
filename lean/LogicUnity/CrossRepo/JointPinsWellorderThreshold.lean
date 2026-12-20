import LogicUnity.CrossRepo.JointPinsWellorderCountable

/-!
# A one-sided criterion without totality, divisibility or reflection
assumptions

Use the critical actions of the finite self-applications. The first
inequality drops the leading term of a purported bad run. The second
inequality keeps that run bad. Hence even total Laver F follows.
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


variable [WellFoundedLT α] {B : EmbeddingAlgebra.{v,w} α} {J : B.A}

def actions (B : EmbeddingAlgebra α) (J : B.A) : ℕ → α → α :=
  fun i => B.act (uWord B J i)

theorem of_cover (c : RootCover B J) : Solvable (actions B J) := by
  intro A u
  obtain ⟨g,r,h⟩ := c A u
  refine ⟨RootCover.pull B g,(RootCover.pull_strict _).mono h,?_,?_⟩
  · intro a t
    change RootCover.pull B g (B.act (uWord B J 0) a) ≤ a
    have k : B.act (uWord B J 0) a = B.act g a := RootCover.common r (h t)
    rw [k,RootCover.pull_act]
  exact fun i a t => (RootCover.pull_shift r i (h t)).symm.le

namespace Solvable
open RootCover
variable (h : Solvable (actions B J))
include h

theorem restrict (p : ℕ → α) :
    ∃ t : α → α, (∀ n, t (actions B J 0 (p n)) ≤ p n) ∧
      (∀ m n, p (n+1) < actions B J (m+1) (p n) →
        t (p (n+1)) < actions B J m (t (p n))) ∧
      (p 1 < actions B J 0 (p 0) → t (p 1) < p 0) := by
  let S : SmallSet α := ⟨Set.range p,Set.countable_range p⟩
  let A := close (actions B J) S
  obtain ⟨t,d,v,u⟩ := h A.val A.prop
  have e (n : ℕ) : p n ∈ A.val := inside (Set.mem_range_self n)
  exact ⟨t,fun n => v _ (e n),fun m n l =>
    (d (e _) (more _ (e _)) l).trans_le (u m _ (e n)),
    fun l => (d (e _) (more _ (e _)) l).trans_le (v _ (e 0))⟩

theorem noBad (m : ℕ) (p : ℕ → α) : ¬ Bad B J m p := by
  induction m generalizing p with
  | zero =>
    suffices ∀ a : α, ∀ q, q 0 = a → ¬ Bad B J 0 q from this (p 0) p rfl
    intro a
    induction a using (wellFounded_lt (α:=α)).induction with
    | h a ih =>
      rintro q rfl b
      obtain ⟨t,_,u,v⟩ := h.restrict q
      refine ih _ (v (b 0)) (fun n => t (q (n+1))) rfl ?_
      exact fun n => u (0+n) (n+1) (b (n+1))
  | succ m ih =>
    intro b
    obtain ⟨t,_,u,_⟩ := h.restrict p
    refine ih (t ∘ p) (fun n => u (m+n) n ?_)
    rw [Nat.add_right_comm m n 1]
    exact b n

theorem total : FTotal := total_of_noBad h.noBad

theorem critical : Critical := by
  let L := leveled_of_F h.total
  let g := OrderEmbedding.ofStrictMono (gamma B J) (RealizeAbstractTables.strict B J)
  refine ⟨L,h.test g ?_⟩
  intro i n
  change gamma B J (step (D := initial L) (root L) i n) ≤ B.act (uWord B J i) (gamma B J n)
  rw [Full.moves L,read_critical]

theorem tables : Tables := critical_tables.mp h.critical

end Solvable

def HasBounds : Prop :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (J : B.A), Solvable (actions B J)

theorem critical_iff : Critical ↔ HasBounds := by
  constructor
  · intro h
    obtain ⟨α,l,w,B,J,c⟩ := critical_cover.mp h
    exact ⟨α,l,w,B,J,of_cover c⟩
  rintro ⟨α,l,w,B,J,h⟩
  exact h.critical

theorem tables_iff : Tables ↔ HasBounds := critical_tables.symm.trans critical_iff

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.of_cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Solvable.noBad
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Solvable.total
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Solvable.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.critical_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.tables_iff
