import LogicUnity.CrossRepo.PointerCoverGentzen
import Mathlib.Combinatorics.Compactness

/-!
# Finite bad-sequence bounds for the executable pure covering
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

abbrev Box (n : ℕ) := {w : Word // Allowed w ∧ w.length ≤ n}

def pack (n : ℕ) (w : Box n) : Fin (n+1) × (Fin n → Fin (n+3)) :=
  (⟨w.val.length,by have h := w.property.2;omega⟩,
    fun i => if h : i.val < w.val.length then
      ⟨w.val[i.val],by have p := w.property.1 _ h; omega⟩ else 0)

instance (n : ℕ) : Finite (Box n) := by
  apply Finite.of_injective (pack n)
  intro a b h
  apply Subtype.ext
  have l := congrArg (fun p => p.1.val) h
  apply List.ext_getElem l
  intro i ha hb
  have m := a.property.2
  have k := congrArg (fun p => (p.2 ⟨i,ha.trans_le m⟩).val) h
  simpa only [pack,dif_pos ha,dif_pos hb] using k

def FiniteTest (B : ℕ → ℕ) (N : ℕ) := ∀ f : Fin N → Word,
  (∀ i, Allowed (f i) ∧ (f i).length ≤ B i.val) →
    ∃ i j, i < j ∧ test (f i) (f j) = true

theorem finite_test (B : ℕ → ℕ) : ∃ N, FiniteTest B N := by
  classical
  by_contra r
  have p (s : Finset ℕ) : ∃ f : (i : ℕ) → Box (B i),
      ∀ i ∈ s, ∀ j ∈ s, i < j → test (f i).val (f j).val ≠ true := by
    let N := s.sup id + 1
    have q : ¬FiniteTest B N := fun t => r ⟨_,t⟩
    unfold FiniteTest at q
    push Not at q
    obtain ⟨f,l,a⟩ := q
    refine ⟨fun i => if h : i < N then ⟨f ⟨i,h⟩,l ⟨i,h⟩⟩ else
      ⟨[],Val.zero.ok,Nat.zero_le _⟩,?_⟩
    intro i hi j hj ij
    have b : j < N := Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj)
    simp only [dif_pos (ij.trans b),dif_pos b]
    exact a ⟨i,ij.trans b⟩ ⟨j,b⟩ ij
  choose f u using p
  obtain ⟨g,a⟩ := Finset.rado_selection f
  obtain ⟨i,j,h,t⟩ := pure_principle (fun i => (g i).val) (fun i => (g i).property.1)
  obtain ⟨s,l,b⟩ := a {i,j}
  simp only [b i (by simp),b j (by simp)] at t
  exact u s i (l (by simp)) j (l (by simp)) h t

theorem consistency_finite (h : ∀ B, ∃ N, FiniteTest B N) : IsEmpty (Deriv []) := by
  constructor
  intro d
  obtain ⟨N,v⟩ := h (fun i => (trace d i).length)
  obtain ⟨i,j,l,u⟩ := v (fun i => trace d i.val) (fun _ => ⟨legal _ _,le_rfl⟩)
  exact Bool.false_ne_true ((bad d (show i.val < j.val from l)).symm.trans u)

end ProofWord

#print axioms ProofWord.finite_test
#print axioms ProofWord.consistency_finite

end
end LogicUnity.CrossRepo.PointerCover.Stack
