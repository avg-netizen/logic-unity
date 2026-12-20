import LogicUnity.CrossRepo.JointPinsIntervalProducts

/-!
# Partial product on all nonempty intervals of natural numbers

The return graph, and thus the recognition proof, makes no reference
to a particular representation of the points strictly between seeds.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v

structure Segment where
  lo : ℕ
  hi : ℕ
  lt : lo < hi
  deriving DecidableEq, Repr

namespace Segment
variable {x y z : Segment}

theorem ext (a : x.lo = y.lo) (b : x.hi = y.hi) : x = y := by
  cases x; cases y
  congr

def acts (x : Segment) (i j : ℕ) :=
  (i < x.lo ∧ j = i) ∨ (i = x.lo ∧ j = x.hi) ∨ (x.hi ≤ i ∧ j = i+1)

def prod (x y : Segment) : Option Segment :=
  if x.hi ≤ y.lo then some ⟨y.lo+1,y.hi+1,Nat.succ_lt_succ y.lt⟩
  else if h : x.hi ≤ y.hi then
    if x.lo = y.lo then some ⟨x.hi,y.hi+1,Nat.lt_succ_of_le h⟩
    else if y.lo < x.lo then some ⟨y.lo,y.hi+1,y.lt.trans (Nat.lt_succ_self _)⟩
    else none
  else if y.hi = x.lo ∧ x.hi = x.lo+1 then
    some ⟨y.lo,y.hi+1,y.lt.trans (Nat.lt_succ_self _)⟩
  else none

theorem arithmetic (p : x.acts y.lo z.lo) (q : x.acts y.hi z.hi)
    (l : x.lo ≤ y.hi) (t : y.hi = x.lo → x.hi = x.lo+1) : x.prod y = some z := by
  have a := x.lt
  have b := y.lt
  have c := z.lt
  unfold acts at p q
  unfold prod
  split_ifs <;> first | (apply congrArg some; apply ext <;> dsimp <;> omega) | omega

theorem hit (p : x.prod y = some z) : x.acts y.lo z.lo := by
  have a := x.lt
  have b := y.lt
  unfold prod at p
  split_ifs at p <;> cases p <;> simp [acts] <;> omega

end Segment

variable {X : Type u} [LinearOrder X] {s : ℕ → X} {F : Segment → X → X}
  {x y z : Segment}

structure Axis (s : ℕ → X) (F : Segment → X → X) : Prop where
  inc : StrictMono s
  read : ∀ x i j, F x (s i) = s j ↔ x.acts i j
  increase : ∀ x, StrictMono (F x ∘ s)

namespace Axis
variable (h : Axis s F)
include h

theorem first (x : Segment) : F x (s x.lo) = s x.hi :=
  (h.read x _ _).mpr (.inr (.inl ⟨rfl,rfl⟩))

theorem early (x : Segment) {i : ℕ} (l : i < x.lo) : F x (s i) = s i :=
  (h.read x _ _).mpr (.inl ⟨l,rfl⟩)

theorem late (x : Segment) {i : ℕ} (l : x.hi ≤ i) : F x (s i) = s (i+1) :=
  (h.read x _ _).mpr (.inr (.inr ⟨l,rfl⟩))

theorem gap (x : Segment) {i : ℕ} (l : x.lo < i) (r : i < x.hi) :
    s x.hi < F x (s i) ∧ F x (s i) < s (x.hi+1) :=
  ⟨(h.first x).symm.trans_lt (h.increase x l),
    (h.increase x r).trans_eq (h.late x le_rfl)⟩

theorem faithful : Function.Injective F := by
  intro x y e
  have b := h.first x
  have c := h.first y
  have u := x.lt
  have v := y.lt
  rcases lt_trichotomy x.lo y.lo with t|t|t
  · rw [e,h.early y t] at b
    exact (u.ne (h.inc.injective b)).elim
  · rw [e,t,c] at b
    exact Segment.ext t (h.inc.injective b).symm
  rw [←e,h.early x t] at c
  exact (v.ne (h.inc.injective c)).elim

end Axis

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Segment.arithmetic
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Segment.hit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Axis.gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Axis.faithful
