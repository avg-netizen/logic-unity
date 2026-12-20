import LogicUnity.CrossRepo.JointPinsWellorderBinary

/-!
# Scheduling all requirements with a fixed sequence of labels

The cursor enumerates pairs of a request type and a variable. A
missing request goes back to the same variable by a weak edge.
Such a return is free for extensive actions.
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


namespace Binary

variable {c : Word → Bool} {p : Word → α} {R : Problem} {r : ℕ}

def Requires (R : Problem) (i j k : ℕ) :=
  if k = 0 then R.lt j i else R.move k.pred i j

open Classical in
noncomputable def destination (R : Problem) (i n : ℕ) :=
  if Requires R i (Nat.unpair n).2 (Nat.unpair n).1 then (Nat.unpair n).2 else i

open Classical in
noncomputable def bit (R : Problem) (i n : ℕ) :=
  if (Nat.unpair n).1 = 0 ∧ R.lt (Nat.unpair n).2 i then true else false

theorem strict_request {i j : ℕ} (h : R.lt j i) :
    destination R i (Nat.pair 0 j) = j ∧ bit R i (Nat.pair 0 j) = true := by
  simp [destination,Requires,bit,h]

theorem weak_request {i j k : ℕ} (h : R.move k i j) :
    destination R i (Nat.pair (k+1) j) = j ∧ bit R i (Nat.pair (k+1) j) = false := by
  simp [destination,Requires,bit,h]

theorem scheduled {x : ℕ → α} (e : ∀ k a, a ≤ f k a) (m : R.Solves f x) (i n : ℕ) :
    if bit R i n then x (destination R i n) < x i
    else x (destination R i n) ≤ f (Nat.unpair n).1.pred (x i) := by
  obtain ⟨k,j,v⟩ : ∃ k j, Nat.pair k j = n := ⟨_,_,Nat.pair_unpair n⟩
  subst n
  cases k with
  | zero =>
    by_cases h : R.lt j i
    · simpa [destination,bit,Requires,h] using m.1 j i h
    simpa [destination,bit,Requires,h] using e 0 (x i)
  | succ k =>
    by_cases h : R.move k i j
    · simpa [destination,bit,Requires,h] using m.2 k i j h
    simpa [destination,bit,Requires,h] using e k (x i)

noncomputable def follow (R : Problem) (i : ℕ) : Word → ℕ
  | [] => i
  | false :: w => follow R i w
  | true :: w => destination R (follow R i w) (cursor w)

noncomputable def color (R : Problem) (i : ℕ) (w : Word) :=
  bit R (follow R i w) (cursor w)

theorem unfold_solution {x : ℕ → α} (e : ∀ k a, a ≤ f k a) (m : R.Solves f x) (i : ℕ) :
    FitsTree f (color R i) (x ∘ follow R i) :=
  ⟨fun _ => le_rfl,fun w => scheduled e m (follow R i w) (cursor w)⟩

end Binary

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.strict_request
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.weak_request
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.scheduled
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.unfold_solution
