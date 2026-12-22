import LogicUnity.CrossRepo.PointerCoverNormalRank
import LogicUnity.CrossRepo.PointerCoverParseOccurs

/-!
# Pointer elimination uses exactly the previously allocated indices
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
open Script
variable {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}
variable {u v a b c e : Expr} {s t : Cnf} {f g : NONote}
open TransfiniteVeblenCodeSem (Diag FixAll sec_fix sec_zero_coef base_fix_of_sec)
open Alexander313.Carlson (coreBound)
variable {a' b' : Expr} {m : ℕ}
open Parse (occurs occurs_process)
variable {A H : Script} {l : ℕ} {z : Word}

def Scoped (d : ℕ) (w : Word) :=
  ∀ k (h : k < w.length), w[k] < d+k

theorem scoped_iff : Scoped d w ↔ Allowed (lower d w) := by
  simp only [Scoped,Allowed,lower,List.length_map,List.getElem_map,low]
  constructor
  · intro h k l
    have := h k l
    split_ifs <;> omega
  intro h k l
  have j := h k l
  split_ifs at j
  · omega
  obtain ⟨_,v⟩ := j.resolve_left id
  omega

theorem scoped_of_allowed (l : Allowed w) : Scoped 3 w := by
  intro i p
  rcases l i p with e|⟨_,e⟩ <;> omega

theorem Scoped.cons (h : Scoped d (i::w)) : i < d ∧ Scoped (d+1) w := by
  refine ⟨h 0 (by simp),?_⟩
  intro j k
  have := h (j+1) (by simpa)
  rw [List.getElem_cons_succ] at this
  omega

theorem excludeAt (i : ℕ) (a : Script) : ¬ occurs i (select i false a) := by
  induction a with
  | nil => exact id
  | say j =>
    by_cases w : j = i
    · subst j; simp [select,occurs]
    simp [select,occurs,w]
  | seq _ _ x y => simp [select,occurs,x,y]
  | loop _ _ x _ => exact x

theorem eliminate (H : Script) (l : ¬ occurs i A) :
    ¬ occurs i (process i A H) := by
  induction H generalizing A with
  | nil => exact l
  | say j =>
    rw [process]
    split
    · exact l
    · rename_i ne
      exact fun v => Or.elim v l ne
  | seq _ _ p q => exact q (p l)
  | loop a _ p _ =>
    simp only [process]
    split
    · split <;> exact fun v => Or.elim v l (excludeAt i a)
    exact p l

theorem bound_free (l : Scoped d w) (v : occurs i (Script.read d w)) : i < d := by
  induction w generalizing d with
  | nil => contradiction
  | cons j w a =>
    obtain ⟨m,k⟩ := l.cons
    rw [Script.read] at v
    by_cases ne : i = d
    · subst i; exact (eliminate _ (A := .say j) m.ne v).elim
    rcases (occurs_process ne ..).mp v with u|u
    · exact (show j = i from u) ▸ m
    have := a k u
    omega

#print axioms scoped_iff
#print axioms eliminate
#print axioms bound_free

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
