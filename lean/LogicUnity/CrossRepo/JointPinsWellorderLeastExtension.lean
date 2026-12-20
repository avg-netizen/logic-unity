import LogicUnity.CrossRepo.JointPinsWellorderPatching

/-!
# Advancing by one domain

A separate extension at each individual argument suffices. The
pointwise least ranking on the larger domain retains every old
value, whether or not the proposed extensions agreed elsewhere.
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


variable {β : Type} [LinearOrder β] {u : ℕ → β → β}
variable {S T : Set β} {C : Set (Set β)} {p q : β → α}
variable {a b : β}

variable [WellFoundedLT α]

theorem best_of_exists (e : ∃ p, Rates u f S p) :
    ∃ p, Rates u f S p ∧ ∀ q, Rates u f S q → ∀ a, p a ≤ q a := by
  let values (a : β) := {x | ∃ p, Rates u f S p ∧ p a = x}
  have d (a : β) : (values a).Nonempty := ⟨_,e.choose,e.choose_spec,rfl⟩
  let p (a : β) := wellFounded_lt.min (values a) (d a)
  have at_a (a : β) : ∃ q, Rates u f S q ∧ q a = p a := wellFounded_lt.min_mem _ (d a)
  have bound (q : β → α) (w : Rates u f S q) (a : β) : p a ≤ q a :=
    wellFounded_lt.min_le (s := values a) ⟨q,w,rfl⟩
  refine ⟨p,⟨?_,?_⟩,bound⟩
  · intro a l b r t
    obtain ⟨q,w,h⟩ := at_a b
    exact (bound q w a).trans_lt ((w.1 l r t).trans_eq h)
  intro i a l
  obtain ⟨q,w,h⟩ := at_a a
  rw [←h]
  exact (bound q w _).trans (w.2 i a l)

theorem start (e : ∃ p, Rates u f S p) (v : ∀ T ∈ C, S ⊆ T) : Stable u f C S := by
  obtain ⟨p,w,b⟩ := best_of_exists e
  exact ⟨p,w,fun T t _ q d a _ => b q (d.restrict (v T t)) a⟩

theorem advance (e : Stable u f C S) (k : S.Nonempty)
    (v : ∀ B ∈ C, B ⊆ S ∨ T ⊆ B)
    (r : ∀ p, Rates u f S p → ∀ a ∈ S, ∃ q, Rates u f T q ∧ q a ≤ p a) :
    Stable u f C T := by
  obtain ⟨p,b⟩ := e
  obtain ⟨a,m⟩ := k
  obtain ⟨q,w,_⟩ := r p b.1 a m
  obtain ⟨g,d,l⟩ := best_of_exists (show ∃ q, Rates u f T q from ⟨q,w⟩)
  refine ⟨g,d,?_⟩
  intro B t _ y s x j
  rcases v B t with u|u
  · obtain ⟨z,i,h⟩ := r p b.1 x (u j)
    exact (l z i x).trans (h.trans (b.2 B t u y s x j))
  exact l y (s.restrict u) x

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.best_of_exists
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.advance
