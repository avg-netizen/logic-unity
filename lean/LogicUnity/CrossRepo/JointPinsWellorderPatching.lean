import LogicUnity.CrossRepo.JointPinsWellorderTransport

/-!
# Least compatible rankings of a chain of domains

On each domain a ranking must be strictly increasing and satisfy the
indicated inequalities. Stability asks for minimality on every earlier
domain at once. A union of stable domains is stable.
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

def Rates (u : ℕ → β → β) (f : ℕ → α → α) (S : Set β) (p : β → α) :=
  StrictMonoOn p S ∧ ∀ i a, a ∈ S → p (u i a) ≤ f i (p a)

theorem Rates.restrict (h : Rates u f T p) (v : S ⊆ T) : Rates u f S p :=
  ⟨h.1.mono v,fun i a w => h.2 i a (v w)⟩

def Best (u : ℕ → β → β) (f : ℕ → α → α) (C : Set (Set β)) (S : Set β) (p : β → α) :=
  Rates u f S p ∧ ∀ T ∈ C, T ⊆ S → ∀ q, Rates u f T q → ∀ a ∈ T, p a ≤ q a

def Stable (u : ℕ → β → β) (f : ℕ → α → α) (C : Set (Set β)) (S : Set β) :=
  ∃ p, Best u f C S p

def Nested (C : Set (Set β)) := ∀ S ∈ C, ∀ T ∈ C, S ⊆ T ∨ T ⊆ S

theorem Best.bound (h : Best u f C S p) (s : S ∈ C) (n : Nested C)
    (t : T ∈ C) (v : Rates u f T q) (l : a ∈ S) (r : a ∈ T) : p a ≤ q a := by
  rcases n S s T t with e|e
  · exact h.2 S s (Set.Subset.refl _) q (v.restrict e) a l
  exact h.2 T t e q v a r

theorem Best.agree (h : Best u f C S p) (s : S ∈ C) (n : Nested C)
    (t : T ∈ C) (v : Best u f C T q) (l : a ∈ S) (r : a ∈ T) : p a = q a :=
  (h.bound s n t v.1 l r).antisymm (v.bound t n s h.1 r l)

theorem patch [Nonempty α] (n : Nested C)
    (closed : ∀ S ∈ C, ∀ i a, a ∈ S → u i a ∈ S)
    (cover : ∀ a ∈ T, ∃ S ∈ C, S ⊆ T ∧ a ∈ S ∧ Stable u f C S) :
    Stable u f C T := by
  classical
  have localAt (a : β) (v : a ∈ T) : ∃ p, ∃ S ∈ C, a ∈ S ∧ Best u f C S p := by
    obtain ⟨S,s,_,l,q,w⟩ := cover a v
    exact ⟨q,S,s,l,w⟩
  let g (a : β) := if v : a ∈ T then (localAt a v).choose a else Classical.arbitrary α
  have equalAt {a : β} (v : a ∈ T) {S : Set β} {p : β → α} (s : S ∈ C)
      (w : Best u f C S p) (l : a ∈ S) : g a = p a := by
    rw [show g a = _ from dif_pos v]
    obtain ⟨R,r,k,b⟩ := (localAt a v).choose_spec
    exact b.agree r n s w k l
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro a l b r d
    obtain ⟨Q,q,_,i,p,h⟩ := cover a l
    obtain ⟨R,t,_,k,w,e⟩ := cover b r
    rcases n Q q R t with j|j
    · rw [equalAt l t e (j i),equalAt r t e k]
      exact e.1.1 (j i) k d
    rw [equalAt l q h i,equalAt r q h (j k)]
    exact h.1.1 i (j k) d
  · intro i a l
    obtain ⟨Q,q,v,m,p,h⟩ := cover a l
    have t := closed Q q i a m
    rw [equalAt l q h m,equalAt (v t) q h t]
    exact h.1.2 i a m
  intro S s v p w a l
  obtain ⟨Q,q,_,m,y,h⟩ := cover a (v l)
  rw [equalAt (v l) q h m]
  exact h.bound q n s w m l

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Best.agree
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.patch
