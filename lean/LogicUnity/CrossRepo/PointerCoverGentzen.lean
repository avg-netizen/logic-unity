import LogicUnity.CrossRepo.PointerCoverCompare
import LogicUnity.CrossRepo.PaUseGentzenDescent

/-!
# Concrete bad sequences for the pure word test from Gentzen descent
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
variable {s t w z : Word} {P Q : Pat}
open Script
open BOPath.Above BOPath.Above.Words RawFrozenSuffixCopy
open EffectiveSelfIndexedEpsilon PaUseGentzenDescent
variable {c e : Code} {m n i j : ℕ}

namespace ProofWord

def copies (w : Word) : ℕ → Word
  | 0 => []
  | n+1 => PointerCover.join (copies w n) w

theorem copies_val (a : Val w α) (n : ℕ) : Val (copies w n) (α*n) := by
  induction n with
  | zero => simpa [copies] using Val.zero
  | succ n ih => rw [copies,Nat.cast_succ,mul_add_one]; exact ih.join a

def write : Code → Word
  | .zero => []
  | .eps _ => []
  | .node a k r => PointerCover.join (copies (0 :: rise 4 (write a)) k) (write r)

theorem readback (h : Good0 c) : Val (write c) (eval c) := by
  induction c with
  | zero => exact Val.zero
  | eps => cases h.2
  | node a k r p q =>
    obtain ⟨ha,hr,_⟩ := good0_node_iff.mp h
    exact (copies_val (p ha).raise k).join (q hr)

theorem reflects (a : Good0 c) (b : Good0 e) :
    below (write c) (write e) = true ↔ less c e = true :=
  (below_iff (readback a).ok (readback b).ok (readback a).rank (readback b).rank).trans
    (semantic_lt_and_eq _ _ ((valid_iff _).mp a.1) ((valid_iff _).mp b.1)).1.symm

theorem reject (a : Good0 c) (b : Good0 e) (l : less e c = true) :
    test (write c) (write e) = false := by
  have h := (semantic_lt_and_eq _ _ ((valid_iff _).mp b.1) ((valid_iff _).mp a.1)).1.mp l
  apply Bool.eq_false_iff.mpr
  intro t
  exact h.not_ge ((test_iff.mp t).mono (readback a).ok (readback b).ok
    (readback a).rank (readback b).rank)

def trace (d : Deriv []) (n : ℕ) : Word := write (descent d n)

theorem legal (d : Deriv []) (n : ℕ) : Allowed (trace d n) := (readback (descent_good0 d n)).ok

theorem falls (d : Deriv []) (l : i < j) : less (descent d j) (descent d i) = true := by
  induction j, l using Nat.le_induction with
  | base => exact descent_strict d i
  | succ j _ ih =>
    exact EffectiveSelfIndexedEpsilonOrder.less_trans _ _ _ (descent_strict d j) ih

theorem bad (d : Deriv []) (l : i < j) : test (trace d i) (trace d j) = false :=
  reject (descent_good0 d i) (descent_good0 d j) (falls d l)

def Principle := ∀ w : ℕ → Word, (∀ i, Allowed (w i)) → ∃ i j, i < j ∧ test (w i) (w j) = true

theorem consistency (w : Principle) : IsEmpty (Deriv []) := by
  constructor
  intro d
  obtain ⟨i,j,l,u⟩ := w (trace d) (legal d)
  exact Bool.false_ne_true ((bad d l).symm.trans u)

theorem pure_principle : Principle := by
  intro w _
  obtain ⟨i,j,l,u⟩ := cover_wqo w
  exact ⟨i,j,l,test_iff.mpr u⟩

end ProofWord

#print axioms ProofWord.readback
#print axioms ProofWord.reflects
#print axioms ProofWord.bad
#print axioms ProofWord.consistency
#print axioms ProofWord.pure_principle

end
end LogicUnity.CrossRepo.PointerCover.Stack
