import LogicUnity.CrossRepo.JointPinsWellorderCommutation

/-!
# Enumerating one ranking problem

Repeated representatives are permitted. The order and the graphs
of the input actions suffice to encode the inequalities on natural
numbers.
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
variable {S : Set β} {p : β → α} {e : ℕ → β} {y : ℕ → α}

def numbered (u : ℕ → β → β) (e : ℕ → β) : Problem :=
  ⟨fun i j => e i < e j,fun k i j => e j = u k (e i)⟩

theorem Rates.numbered_solves (w : S = Set.range e) (h : Rates u f S p) :
    (numbered u e).Solves f (p ∘ e) := by
  have m (i : ℕ) : e i ∈ S := w.symm ▸ Set.mem_range_self i
  refine ⟨fun i j l => h.1 (m i) (m j) l,?_⟩
  intro k i j t
  exact (congrArg p (show e j = u k (e i) from t)).trans_le (h.2 k _ (m _))

omit [LinearOrder β] in
theorem named (w : S = Set.range e) (a : β) (v : a ∈ S) :
    e (Function.invFun e a) = a := Function.invFun_eq (show a ∈ Set.range e from w ▸ v)

theorem unnumber (w : S = Set.range e) (c : ∀ k a, a ∈ S → u k a ∈ S)
    (h : (numbered u e).Solves f y) : Rates u f S (y ∘ Function.invFun e) := by
  refine ⟨?_,?_⟩
  · intro a v b t l
    exact h.1 _ _ ((named w a v).trans_lt (l.trans_eq (named w b t).symm))
  intro k a v
  exact h.2 k _ _ ((named w _ (c k a v)).trans (congrArg (u k) (named w a v).symm))

theorem Optimal.formula [WellFoundedLT α] (w : S = Set.range e)
    (c : ∀ k a, a ∈ S → u k a ∈ S) (h : Optimal u f S p)
    (t : (numbered u e).Feasible f) {a : β} (v : a ∈ S) :
    p a = Problem.least t (Function.invFun e a) := by
  refine (h.2 _ (unnumber w c (Problem.solves_least t)) a v).antisymm ?_
  exact (Problem.minimum t (h.1.numbered_solves w) _).trans_eq (congrArg p (named w a v))


end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Rates.numbered_solves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.unnumber
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Optimal.formula
