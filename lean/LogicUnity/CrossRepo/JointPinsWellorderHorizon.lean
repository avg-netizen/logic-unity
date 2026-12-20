import LogicUnity.CrossRepo.JointPinsWellorderHeight

/-!
# An upper bound using elementary maps of a ranked structure

The primitive objects in this construction are points and bounded graph
codes. A map is eligible when it moves a rank point and preserves a
fragment of the first-order language. The fragment includes the assertion
that a coded restriction preserves any previously considered formula.
Application is not part of the data.

No identification of these hypotheses with a particular set-theoretic
large cardinal is assumed.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA

universe v w
variable {κ : Type v} [LinearOrder κ] {M : Type w}

/-- The points name the levels of an exhaustive increasing hierarchy.
Every map from one level into another has a code. -/
structure Horizon (κ : Type v) [LinearOrder κ] (M : Type w) where
  point : κ ↪ M
  inside : M → M → Prop
  eval : M → M → M
  ordinal : ∀ i j, inside (point i) (point j) ↔ i < j
  increasing : ∀ {i j}, i ≤ j → ∀ {x}, inside x (point i) → inside x (point j)
  exhaustive : ∀ x, ∃ i, inside x (point i)
  graphs : ∀ (i j : κ) (f : M → M),
    (∀ x, inside x (point i) → inside (f x) (point j)) →
    ∃ c, ∀ x, inside x (point i) → eval c x = f x

namespace Horizon
variable {H : Horizon κ M} {i j : κ} {a b c : M}
variable {f g e : M → M}

def Represents (H : Horizon κ M) (i : κ) (a : M) (f : M → M) :=
  ∀ x, H.inside x (H.point i) → H.eval a x = f x

def Same (H : Horizon κ M) (d a b : M) :=
  ∀ x, H.inside x d → H.eval a x = H.eval b x

def Fixes (H : Horizon κ M) (d a : M) :=
  ∀ x, (∃ i, H.point i = x) → H.inside x d → H.eval a x = x

def Pass (H : Horizon κ M) {ι : Type} (R : (ι → M) → Prop) (d a : M) :=
  ∀ p, (∀ t, H.inside (p t) d) → (R p ↔ R (H.eval a ∘ p))

inductive Test (H : Horizon κ M) : {ι : Type} → ((ι → M) → Prop) → Prop
  | point : Test H (fun p : Fin 1 → M => ∃ i, H.point i = p 0)
  | member : Test H (fun p : Fin 2 → M => H.inside (p 0) (p 1))
  | value : Test H (fun p : Fin 3 → M => H.eval (p 0) (p 1) = p 2)
  | same : Test H (fun p : Fin 3 → M => H.Same (p 0) (p 1) (p 2))
  | fixes : Test H (fun p : Fin 2 → M => H.Fixes (p 0) (p 1))
  | pass {ι : Type} [Finite ι] {R : (ι → M) → Prop} :
      Test H R → Test H (fun p : Fin 2 → M => H.Pass R (p 0) (p 1))

def Logical (H : Horizon κ M) (f : M → M) :=
  ∀ {ι : Type} [Finite ι] {R : (ι → M) → Prop}, H.Test R → ∀ p, R p ↔ R (f ∘ p)

def Moves (H : Horizon κ M) (f : M → M) :=
  ∃ i, f (H.point i) ≠ H.point i

abbrev Arrow (H : Horizon κ M) := {f : M → M // H.Logical f ∧ H.Moves f}

theorem Logical.member (h : H.Logical f) (a b : M) :
    H.inside a b ↔ H.inside (f a) (f b) := h .member ![a,b]

theorem Logical.value (h : H.Logical f) (a x : M) : H.eval (f a) (f x) = f (H.eval a x) :=
  (h .value ![a,x,H.eval a x]).mp rfl

theorem Logical.same (h : H.Logical f) (d a b : M) :
    H.Same d a b ↔ H.Same (f d) (f a) (f b) := h .same ![d,a,b]

theorem Logical.fixes (h : H.Logical f) (d a : M) :
    H.Fixes d a ↔ H.Fixes (f d) (f a) := h .fixes ![d,a]

theorem Logical.pass (h : H.Logical f) {ι : Type} [Finite ι] {R : (ι → M) → Prop}
    (r : H.Test R) (d a : M) :
    H.Pass R d a ↔ H.Pass R (f d) (f a) := h (.pass r) ![d,a]

theorem Logical.point (h : H.Logical f) (i : κ) :
    ∃ j, H.point j = f (H.point i) := (h .point ![H.point i]).mp ⟨i,rfl⟩

variable (a b c : H.Arrow)

noncomputable def index (a : H.Arrow) (i : κ) := (Logical.point a.prop.1 i).choose

theorem point_index (i : κ) : H.point (index a i) = a.val (H.point i) :=
  (Logical.point a.prop.1 i).choose_spec

theorem index_strict : StrictMono (index a) := by
  intro i j h
  rw [← H.ordinal,point_index,point_index,←Logical.member a.prop.1,H.ordinal]
  exact h

theorem index_moves : ∃ i, index a i ≠ i := by
  obtain ⟨i,h⟩ := a.prop.2
  exact ⟨i,fun e => h ((point_index a i).symm.trans (congrArg _ e))⟩

section
variable [WellFoundedLT κ]

noncomputable def firstMove (a : H.Arrow) : κ :=
  wellFounded_lt.min {i | index a i ≠ i} (index_moves a)

theorem first_lt : firstMove a < index a (firstMove a) := by
  have h : index a (firstMove a) ≠ firstMove a := wellFounded_lt.min_mem _ (index_moves a)
  exact lt_of_le_of_ne (index_strict a).le_apply h.symm

theorem earlier (h : i < firstMove a) : index a i = i := by
  by_contra l
  exact h.not_ge (wellFounded_lt.min_le (s:={i | index a i ≠ i}) l)

end

theorem code (i : κ) : ∃ c, H.Represents i c a.val := by
  refine H.graphs i (index a i) a.val ?_
  intro x u
  rw [point_index]
  exact (Logical.member a.prop.1 _ _).mp u

end Horizon

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.index_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.first_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.earlier
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.code
