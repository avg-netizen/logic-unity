import LogicUnity.CrossRepo.JointPinsWellorderOneParameter

/-!
# Preservation and reflection of single-variable upper bounds

In an embedding algebra the first action sends a solution to one
for the shifted actions. The comparison criterion says precisely
that this transport also reflects every bound at a single variable.
The algebra may have only countably many arrows and no square root.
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


variable [WellFoundedLT α] (B : EmbeddingAlgebra.{v,w} α) (J : B.A)

local notation "s" => actions B J

theorem push {P : Problem} {x : ℕ → α} (h : P.Solves s x) :
    P.Solves (tail s) (B.act J ∘ x) := by
  refine ⟨fun i j u => B.act_strictMono J (h.1 _ _ u),?_⟩
  intro k i j u
  change B.act J (x j) ≤ B.act (B.app J (uWord B J k)) (B.act J (x i))
  rw [B.act_app]
  exact (B.act_strictMono J).monotone (h.2 _ _ _ u)

theorem push_bound {P : Problem} {r : ℕ} {a : α} (h : P.AtMost s r a) :
    P.AtMost (tail s) r (B.act J a) := by
  obtain ⟨x,w,b⟩ := h
  exact ⟨_,push B J w,(B.act_strictMono J).monotone b⟩

def CutAgreement :=
  ∀ (P : Problem) (r : ℕ) (a : α), P.AtMost s r a ↔ P.AtMost (tail s) r (B.act J a)

theorem cut_iff : CutAgreement B J ↔ Solvable s :=
  (show CutAgreement B J ↔ Reflects s from
    ⟨fun h P r a => (h P r a).mpr,fun h P r a => ⟨push_bound B J,h P r a⟩⟩).trans solvable_iff.symm

theorem CutAgreement.critical (h : CutAgreement B J) : Critical :=
  ((cut_iff B J).mp h).critical

theorem CutAgreement.tables (h : CutAgreement B J) : Tables :=
  ((cut_iff B J).mp h).tables

theorem CutAgreement.round {P : Problem} (h : CutAgreement B J) (q : P.Feasible s)
    (t : P.Feasible (tail s)) (r : ℕ) (a : α) :
    Problem.least t r ≤ B.act J a ↔ Problem.least q r ≤ a :=
  (Problem.atMost_iff t r _).symm.trans ((h P r a).symm.trans (Problem.atMost_iff q r a))

def SmallWitness : Prop :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (J : B.A),
    Countable B.A ∧ Function.Surjective (term B J) ∧
    (∀ g, B.app g g ≠ J) ∧ CutAgreement B J

theorem critical_small : Critical ↔ SmallWitness := by
  rw [critical_without_roots]
  unfold WithoutRoots SmallWitness
  simp only [cut_iff]

theorem tables_small : Tables ↔ SmallWitness := critical_tables.symm.trans critical_small

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.cut_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.CutAgreement.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.CutAgreement.round
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.critical_small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.tables_small
