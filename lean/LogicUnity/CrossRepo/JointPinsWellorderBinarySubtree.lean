import LogicUnity.CrossRepo.JointPinsWellorderBinaryRequests

/-!
# Every requested successor carries its own full binary test

Following left edges enumerates all requests at the root variable.
After a right edge the cursor resets and the whole remaining tree
tests the destination variable.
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

theorem reset (v w : Word) : cursor (v ++ true :: w) = cursor v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b
    · exact congrArg Nat.succ ih
    rfl

theorem follow_reset (R : Problem) (i : ℕ) (v w : Word) :
    follow R i (v ++ true :: w) = follow R (follow R i (true :: w)) v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b
    · exact ih
    simp only [List.cons_append,follow,ih,reset]

theorem subtree (m : FitsTree f (color R r) p) (w : Word) :
    FitsTree f (color R (follow R r (true :: w))) (fun v => p (v ++ true :: w)) := by
  refine ⟨fun v => m.1 (v ++ true :: w),?_⟩
  intro v
  have t := m.2 (v ++ true :: w)
  simp only [color,label,follow_reset,reset,List.cons_append] at t ⊢
  exact t

def left (n : ℕ) : Word := List.replicate n false

theorem cursor_left (n : ℕ) : cursor (left n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [left,List.replicate_succ,cursor] at *; exact congrArg Nat.succ ih

theorem follow_left (R : Problem) (i n : ℕ) : follow R i (left n) = i := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [left,List.replicate_succ,follow] at *; exact ih

theorem left_le (m : FitsTree f c p) (n : ℕ) : p (left n) ≤ p [] := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [show left (n+1) = false :: left n from List.replicate_succ]
    exact (m.1 _).trans ih

def Possible (f : ℕ → α → α) (R : Problem) (r : ℕ) (a : α) :=
  ∃ p, FitsTree f (color R r) p ∧ p [] = a

theorem Possible.next {a : α} (m : Possible f R r a) (u : ∀ i, Monotone (f i)) (n : ℕ) :
    ∃ b, Possible f R (destination R r n) b ∧
      if bit R r n then b < a else b ≤ f (Nat.unpair n).1.pred a := by
  obtain ⟨p,w,rfl⟩ := m
  have h := subtree w (left n)
  rw [follow,follow_left,cursor_left] at h
  refine ⟨_,⟨_,h,rfl⟩,?_⟩
  have t := w.2 (left n)
  rw [color,label,follow_left,cursor_left] at t
  split at t <;> rename_i e
  · rw [if_pos e]
    exact t.trans_le (left_le w n)
  rw [if_neg e]
  exact t.trans (u _ (left_le w n))

end Binary

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.subtree
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.Possible.next
