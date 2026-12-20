import LogicUnity.CrossRepo.JointPinsWellorderExactMinima

/-!
# A binary family of upper-bound tests

One bit at each vertex chooses the right edge. It is either strict
or uses a predetermined orbital label. The left edge is weak. In
the first version it preserves an upper bound without change.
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

abbrev Word := List Bool

def cursor : Word → ℕ
  | [] => 0
  | true :: _ => 0
  | false :: w => cursor w + 1

def label (w : Word) := (Nat.unpair (cursor w)).1.pred

theorem cursor_le (w : Word) : cursor w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    cases a
    · exact Nat.succ_le_succ ih
    exact Nat.zero_le _

theorem label_le (w : Word) : label w ≤ w.length :=
  (Nat.pred_le _).trans ((Nat.unpair_left_le _).trans (cursor_le w))

def Right (f : ℕ → α → α) (c : Word → Bool) (p : Word → α) :=
  ∀ w, if c w then p (true :: w) < p w else p (true :: w) ≤ f (label w) (p w)

def FitsTree (f : ℕ → α → α) (c : Word → Bool) (p : Word → α) :=
  (∀ w, p (false :: w) ≤ p w) ∧ Right f c p

def Test (f : ℕ → α → α) :=
  ∀ (c : Word → Bool) (p : Word → α) (a : α), FitsTree (tail f) c p → p [] ≤ f 0 a →
    ∃ q, FitsTree f c q ∧ q [] ≤ a

variable {c : Word → Bool} {p : Word → α} {R : Problem} {r : ℕ}

theorem projection (h : Solvable f) (u : Right (tail f) c p) (a : α) :
    ∃ t : α → α, StrictMonoOn t (Set.range p ∪ {f 0 a}) ∧
      t (f 0 a) ≤ a ∧ Right f c (t ∘ p) := by
  let S : RootCover.SmallSet α :=
    ⟨Set.range p ∪ {a},(Set.countable_range p).union (Set.countable_singleton a)⟩
  let T := Solvable.close f S
  obtain ⟨t,v,m,r⟩ := h T.val T.prop
  have k (w) : p w ∈ T.val := Solvable.inside (.inl (Set.mem_range_self w))
  have e : a ∈ T.val := Solvable.inside (.inr rfl)
  refine ⟨t,v.mono ?_,m _ e,?_⟩
  · rintro _ (⟨w,rfl⟩|rfl)
    · exact k _
    exact Solvable.more 0 e
  intro w
  have b := u w
  split at b <;> rename_i d
  · rw [if_pos d]
    exact v (k _) (k _) b
  rw [if_neg d]
  exact (v.monotoneOn (k _) (Solvable.more (label w + 1) (k w)) b).trans (r (label w) _ (k w))

theorem of_solvable (h : Solvable f) : Test f := by
  intro c p a m l
  obtain ⟨t,v,w,k⟩ := projection h m.2 a
  have u (x) : p x ∈ Set.range p ∪ {f 0 a} := .inl (Set.mem_range_self x)
  exact ⟨_,⟨fun x => v.monotoneOn (u _) (u _) (m.1 x),k⟩,
    (v.monotoneOn (u _) (.inr rfl) l).trans w⟩

end Binary

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.label_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.projection
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.of_solvable
