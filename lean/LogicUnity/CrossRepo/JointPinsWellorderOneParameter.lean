import LogicUnity.CrossRepo.JointPinsWellorderProblem

/-!
# One ordinal parameter suffices

A solution at the shifted actions with value bounded by f₀(a) at
one variable must reflect to a solution at the original actions
bounded there by a. The problem itself is just a pair of relations
on the natural numbers.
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


def Reflects (f : ℕ → α → α) :=
  ∀ (P : Problem) (r : ℕ) (a : α), P.AtMost (tail f) r (f 0 a) → P.AtMost f r a

def request (f : ℕ → α → α) (x : ℕ → α) (a : α) : Set α :=
  insert a (insert (f 0 a) (Set.range x ∪ ⋃ k, Set.range (f (k+1) ∘ x)))

omit [LinearOrder α] in
theorem requested (x : ℕ → α) (a : α) : (request f x a).Countable :=
  (((Set.countable_range _).union (Set.countable_iUnion (fun _ => Set.countable_range _))).insert
    (f 0 a)).insert a

theorem Fits.pull {P : Problem} {t : α → α} {x : ℕ → α} {r : ℕ} {a : α}
    (h : Fits f (request f x a) t)
    (m : P.Solves (tail f) x) (l : x r ≤ f 0 a) : P.AtMost f r a := by
  have v (i : ℕ) : x i ∈ request f x a := .inr (.inr (.inl (Set.mem_range_self i)))
  have w (i k : ℕ) : f (k+1) (x i) ∈ request f x a :=
    .inr (.inr (.inr (Set.mem_iUnion.mpr ⟨k,Set.mem_range_self i⟩)))
  refine ⟨t ∘ x,⟨fun i j p => h.1 (v i) (v j) (m.1 i j p),?_⟩,?_⟩
  · intro k i j p
    exact (h.1.monotoneOn (v j) (w i k) (m.2 k i j p)).trans (h.2.2 k _ (v i))
  exact (h.1.monotoneOn (v r) (.inr (.inl rfl)) l).trans (h.2.1 _ (.inl rfl))

theorem Solvable.reflects (h : Solvable f) : Reflects f := by
  rintro P r a ⟨x,m,l⟩
  obtain ⟨t,c⟩ := h _ (requested x a)
  exact c.pull m l

def diagram (f : ℕ → α → α) (x : ℕ → α) : Problem :=
  ⟨fun i j => x i < x j,fun k i j => x j = f (k+1) (x i)⟩

theorem solves_diagram (f : ℕ → α → α) (x : ℕ → α) :
    (diagram f x).Solves (tail f) x :=
  ⟨fun _ _ u => u,fun _ _ _ e => e.le⟩

theorem Reflects.solvable [WellFoundedLT α] (h : Reflects f) : Solvable f := by
  classical
  intro A c
  rcases A.eq_empty_or_nonempty with e|e
  · subst A
    exact ⟨id,by simp [Fits,StrictMonoOn]⟩
  let S := Solvable.close f ⟨A,c⟩
  have u : A ⊆ S.val := fun _ v => Solvable.inside v
  obtain ⟨x,k⟩ := S.prop.exists_eq_range (e.mono u)
  haveI : Nonempty ℕ := inferInstance
  let b := Function.invFun x
  have v (a : α) (t : a ∈ S.val) : x (b a) = a := Function.invFun_eq (show a ∈ Set.range x by rwa [←k])
  have w (a : α) (t : a ∈ A) : (diagram f x).AtMost f (b (f 0 a)) a :=
    h _ _ _ ⟨x,solves_diagram f x,(v _ (Solvable.more 0 (u t))).le⟩
  have p : (diagram f x).Feasible f := by
    obtain ⟨a,t⟩ := e
    obtain ⟨y,q,_⟩ := w a t
    exact ⟨y,q⟩
  let y := Problem.least p
  have d : (diagram f x).Solves f y := Problem.solves_least p
  refine ⟨y ∘ b,?_,fun a t => (Problem.atMost_iff p _ _).mp (w a t),?_⟩
  · intro a l a' l' m
    exact d.1 _ _ ((v _ (u l)).trans_lt (m.trans_eq (v _ (u l')).symm))
  intro i a t
  exact d.2 i (b a) (b (f (i+1) a)) ((v _ (Solvable.more _ (u t))).trans
    (congrArg (f (i+1)) (v _ (u t)).symm))

theorem solvable_iff [WellFoundedLT α] : Solvable f ↔ Reflects f :=
  ⟨Solvable.reflects,Reflects.solvable⟩

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Fits.pull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Reflects.solvable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.solvable_iff
