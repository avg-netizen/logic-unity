import Mathlib.Data.Prod.Lex
import Mathlib.Order.WithBot
import Mathlib.Order.WellFounded
import Mathlib.Order.PiLex

/-!
# A linear order for finite comparison attempts
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

noncomputable section
universe v w
variable {α : Type v} {L : Type w}
variable {i n k m : ℕ}

/-- A coding of arbitrary finite rows of levels, each with one label.
Only entries below the length are read. -/
structure PrefixData (α : Type v) (L : Type w) where
  tag : α → L
  len : α → ℕ
  row : ℕ → α → α
  full : ∀ l n (x : ℕ → α), ∃ a, tag a = l ∧ len a = n ∧ ∀ i < n, row i a = x i

structure PrefixTree (α : Type v) (L : Type w) where
  ok : L → ℕ → (ℕ → α) → Prop
  empty : ∀ l x, ok l 0 x
  take : ∀ {l n x}, ok l n x → ∀ {m}, m ≤ n → ∀ {y}, (∀ i < m, y i = x i) → ok l m y

variable (B : PrefixData α L) (T : PrefixTree α L)
variable {a b : α} {l : L} {x : ℕ → α}

def PrefixTree.Branch (l : L) (x : ℕ → α) := ∀ n, T.ok l n x

open Classical in
def PrefixData.height (a : α) :=
  if T.ok (B.tag a) (B.len a) (fun i => B.row i a) then B.len a else 0

theorem PrefixData.valid (a : α) :
    T.ok (B.tag a) (B.height T a) (fun i => B.row i a) := by
  unfold height
  split
  · assumption
  exact T.empty _ _

def PrefixData.entry (a : α) (i : ℕ) : WithTop α :=
  if i < B.height T a then ↑(B.row i a) else ⊤

theorem PrefixData.realize (t : T.Branch l x) (n : ℕ) :
    ∃ a, B.tag a = l ∧ B.height T a = n ∧ ∀ i < n, B.row i a = x i := by
  obtain ⟨a,r,s,q⟩ := B.full l n x
  refine ⟨a,r,?_,q⟩
  unfold height
  rw [r,s,if_pos (T.take (t n) le_rfl q)]

def PrefixData.key (a : α) : L ×ₗ (Lex (ℕ → WithTop α) ×ₗ α) :=
  toLex (B.tag a,toLex (toLex (B.entry T a), a))

variable [LinearOrder α] [LinearOrder L]

def PrefixData.before (a b : α) := B.key T a < B.key T b

theorem PrefixData.compare (a b : α) : B.before T a b ↔
    B.tag a < B.tag b ∨ B.tag a = B.tag b ∧
    ((∃ i, (∀ k < i, B.entry T a k = B.entry T b k) ∧ B.entry T a i < B.entry T b i) ∨
      (∀ i, B.entry T a i = B.entry T b i) ∧ a < b) := by
  simp only [before,key,Prod.Lex.toLex_lt_toLex,toLex_inj,funext_iff]
  rfl

theorem PrefixData.trich (h : ¬B.before T a b) (v : ¬B.before T b a) : a = b := by
  have e : B.key T a = B.key T b := le_antisymm (le_of_not_gt v) (le_of_not_gt h)
  exact congrArg (fun w : L ×ₗ (Lex (ℕ → WithTop α) ×ₗ α) => (ofLex (ofLex w).2).2) e

theorem PrefixData.bad (t : T.Branch l x) : ¬WellFounded (B.before T) := by
  choose y r s q using B.realize T t
  intro h
  apply (wellFounded_iff_isEmpty_descending_chain.mp h).false
  refine ⟨y,fun n => (B.compare T _ _).mpr (.inr ⟨(r _).trans (r _).symm,.inl ⟨n,?_,?_⟩⟩)⟩
  · intro i u
    simp only [entry,s,if_pos u,if_pos (u.trans (Nat.lt_succ_self n)),q n i u,
      q (n+1) i (u.trans (Nat.lt_succ_self n))]
  simp only [entry,s,if_pos (Nat.lt_succ_self _),if_neg (lt_irrefl _)]
  exact WithTop.coe_lt_top _

#print axioms PrefixData.realize
#print axioms PrefixData.compare
#print axioms PrefixData.trich
#print axioms PrefixData.bad

end

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
