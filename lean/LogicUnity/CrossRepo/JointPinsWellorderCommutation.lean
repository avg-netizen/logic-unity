import LogicUnity.CrossRepo.JointPinsWellorderCoherent

/-!
# Exact commutation of the two least rankings

At one countable prefix compare two orders of operations. One
minimizes with all shifts present, the other omits the first shift
and then reads the old name through the omitted map. Both procedures
must give the very same ordinal.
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


def Optimal {β : Type} (u : ℕ → β → β) (f : ℕ → α → α) (S : Set β) (p : β → α)
    [LinearOrder β] :=
  Rates u f S p ∧ ∀ q, Rates u f S q → ∀ a ∈ S, p a ≤ q a

def Commutes (f : ℕ → α → α) (X : Type) [LinearOrder X] :=
  ∀ x : X, ∀ p, Optimal (axes z X) f (earlier z x) p →
    ∃ q, Optimal (tail (axes z X)) f (earlier z x) q ∧
      ∀ a ∈ earlier z x, q (axes z X 0 a) = p a

theorem previous {p : Pt → α} (h : Rates (tail (axes z X)) f (E x) p) :
    Rates (axes z X) f (E x) (p ∘ axes z X 0) := by
  refine ⟨fun _ l _ r t => h.1 (before_closed z x 0 l) (before_closed z x 0 r)
    ((face z 0).strictMono t),?_⟩
  intro i a l
  have e : axes z X (i+1) (axes z X 0 a) = axes z X 0 (axes z X i a) :=
    face_diamond z (Nat.zero_le i) a
  exact (congrArg p e.symm).trans_le (h.2 i _ (before_closed z x 0 l))

variable [WellFoundedLT α]

theorem optimal_of_exists {β : Type} [LinearOrder β] {u : ℕ → β → β} {S : Set β}
    (e : ∃ p, Rates u f S p) : ∃ p, Optimal u f S p := by
  obtain ⟨p,w,m⟩ := best_of_exists e
  exact ⟨p,w,fun q v a _ => m q v a⟩

theorem commutes_iff : Commutes z f X ↔ Diagonal z f X := by
  constructor
  · intro h x p s a l
    obtain ⟨y,v⟩ := optimal_of_exists (show ∃ q, Rates (axes z X) f (E x) q from ⟨p,s⟩)
    obtain ⟨q,t,w⟩ := h x y v
    exact ⟨q,t.1,(w a l).trans_le (v.2 p s a l)⟩
  intro h x p v
  obtain ⟨q,t,_⟩ := h x p v.1 _ ((T).ready x 0)
  obtain ⟨y,w⟩ := optimal_of_exists (show ∃ q, Rates (tail (axes z X)) f (E x) q from ⟨q,t⟩)
  refine ⟨y,w,?_⟩
  intro a l
  obtain ⟨b,c,d⟩ := h x p v.1 a l
  exact ((w.2 b c _ (before_closed z x 0 l)).trans d).antisymm
    (v.2 _ (previous z w.1) a l)

theorem canonical_commutes (B : EmbeddingAlgebra.{v,w} α) (J : B.A) (L : Leveled) :
    CanonicalTest B J L ↔
      Commutes (D := initial L) (root L) (actions B J) FirstUncountable :=
  (commutes_iff _).symm

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.previous
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.commutes_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.canonical_commutes
