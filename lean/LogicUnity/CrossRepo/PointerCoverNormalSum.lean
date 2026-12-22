import LogicUnity.CrossRepo.PointerCoverNormalLink

/-!
# A legal word realizing a sum of independently chosen weighted powers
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
variable {X : Type 1} [PartialOrder X] [Flow X]
open Flow
variable {ρ σ : ℕ → X} {rnk : ℕ → K}

def plus (d : ℕ) (w z : Word) := w ++ z.map (sh d w.length)

theorem plus_value (rnk : ℕ → K) (d : ℕ) (w z : Word) :
    amount rnk d (plus d w z) = amount rnk d w + amount rnk d z := by
  apply appendedAux w z le_rfl rfl
  intro i
  unfold sh
  split
  · rfl
  have u := rates_flat d rnk
  exact (u _ (by omega)).trans (u i (by omega)).symm

theorem plus_scope (h : Scoped d w) (l : Scoped d z) : Scoped d (plus d w z) := by
  intro j k
  unfold plus at k ⊢
  by_cases e : j < w.length
  · rw [List.getElem_append_left e]
    exact h j e
  rw [List.getElem_append_right (by omega),List.getElem_map]
  simp only [List.length_append,List.length_map] at k
  have u := l (j-w.length) (by omega)
  unfold sh
  split <;> omega

def copies (w : Word) : ℕ → Word
  | 0 => []
  | n+1 => PointerCover.join (copies w n) w

theorem copies_val (h : Val w x) (n : ℕ) : Val (copies w n) (x*n) := by
  induction n with
  | zero => simpa [copies] using Val.zero
  | succ n p =>
    rw [copies,Nat.cast_succ,mul_add_one]
    exact p.join h

def powerWord : ONote → Word
  | .zero => []
  | .oadd a k b => PointerCover.join (copies (0 :: rise 4 (powerWord a)) k.val) (powerWord b)

theorem powerWord_val (a : ONote) : Val (powerWord a) a.repr := by
  induction a with
  | zero => exact Val.zero
  | oadd a k b x y => exact (copies_val x.raise k.val).join y

def digit (d i : ℕ) (f : NONote) := term d i (powerWord f.val)

theorem digit_value (rnk : ℕ → K) (h : i < d) (f : NONote) :
    amount rnk d (digit d i f) = rnk i * ω^f.repr := by
  have l := powerWord_val f.val
  rw [digit,term_value _ h l.ok,exact_size l.ok l.rank]
  rfl

theorem digit_scope (h : i < d) (f : NONote) : Scoped d (digit d i f) :=
  term_scope h (powerWord_val f.val).ok

#print axioms plus_value
#print axioms plus_scope
#print axioms powerWord_val
#print axioms digit_value
#print axioms digit_scope

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
