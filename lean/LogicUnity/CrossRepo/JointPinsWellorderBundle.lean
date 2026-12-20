import LogicUnity.CrossRepo.JointPinsWellorderProblem

/-!
# Combining countably many comparison problems

The pointwise least solution restricts to the least solution of
each component. No coefficients or parameters need to be added.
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


namespace Problem
variable {P : ℕ → Problem} {x : ℕ → α}

def bundle (P : ℕ → Problem) : Problem where
  lt i j := ∃ n u v, i = Nat.pair n u ∧ j = Nat.pair n v ∧ (P n).lt u v
  move k i j :=
    ∃ n u v, i = Nat.pair n u ∧ j = Nat.pair n v ∧ (P n).move k u v

theorem bundle_iff :
    (bundle P).Solves f x ↔ ∀ n, (P n).Solves f (x ∘ Nat.pair n) := by
  constructor
  · exact fun m n =>
      ⟨fun u v h => m.1 _ _ ⟨n,u,v,rfl,rfl,h⟩,fun k u v h => m.2 _ _ _ ⟨n,u,v,rfl,rfl,h⟩⟩
  intro m
  constructor
  · rintro _ _ ⟨n,u,v,rfl,rfl,h⟩
    exact (m n).1 u v h
  rintro k _ _ ⟨n,u,v,rfl,rfl,h⟩
  exact (m n).2 k u v h

def merge (y : ℕ → ℕ → α) (i : ℕ) := y (Nat.unpair i).1 (Nat.unpair i).2

omit [LinearOrder α] in
theorem merge_apply (y : ℕ → ℕ → α) (n i : ℕ) : merge y (Nat.pair n i) = y n i := by
  rw [merge,Nat.unpair_pair]

theorem merged {y : ℕ → ℕ → α} (m : ∀ n, (P n).Solves f (y n)) :
    (bundle P).Solves f (merge y) := by
  apply bundle_iff.mpr
  intro n
  have u : merge y ∘ Nat.pair n = y n := funext fun i => merge_apply y n i
  rw [u]
  exact m n

theorem bundle_feasible (h : ∀ n, (P n).Feasible f) : (bundle P).Feasible f :=
  ⟨_,merged (fun n => (h n).choose_spec)⟩

variable [WellFoundedLT α]

theorem bundle_least (h : (bundle P).Feasible f) (n : ℕ) (u : (P n).Feasible f)
    (i : ℕ) : least h (Nat.pair n i) = least u i := by
  have m := bundle_iff.mp (solves_least h)
  let e (n : ℕ) : (P n).Feasible f := ⟨_,m n⟩
  let y (n : ℕ) := least (e n)
  have w := merged (fun k => solves_least (e k))
  exact ((minimum h w _).trans_eq (merge_apply y n i)).antisymm (minimum u (m n) i)

end Problem

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Problem.bundle_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Problem.bundle_feasible
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Problem.bundle_least
