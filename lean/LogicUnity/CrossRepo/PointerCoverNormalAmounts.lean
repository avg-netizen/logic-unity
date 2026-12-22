import LogicUnity.CrossRepo.PointerCoverNormalStable

/-!
# A uniform inverse to a finite sum of weighted child terms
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

def digits (d : ℕ) : ℕ → Cnf → Word
  | _, [] => []
  | i, (_,f)::s => plus d (digit d i f) (digits d (i+1) s)

theorem digits_scope (l : i + s.length ≤ d) : Scoped d (digits d i s) := by
  induction s generalizing i with
  | nil => intro k h; exact (Nat.not_lt_zero _ h).elim
  | cons hd s a =>
    obtain ⟨z,f⟩ := hd
    rw [List.length_cons] at l
    exact plus_scope (digit_scope (by omega) _) (a (by omega))

def At (F : K → K) (x : Option Expr × NONote) (r : K) : Prop :=
  match x.1 with
  | none => False
  | some u => r = u.val F

def Supplies (F : K → K) (r : ℕ → K) (i : ℕ) (s : Cnf) :=
  ∀ j (v : j < s.length), At F s[j] (r (i+j))

theorem digits_value (h : Jumps T F) (l : i + s.length ≤ d) (v : Supplies F rnk i s) :
    amount rnk d (digits d i s) = cnfVal F s := by
  induction s generalizing i with
  | nil => rfl
  | cons hd s a =>
    obtain ⟨z,f⟩ := hd
    have p : At F (z,f) (rnk i) := v 0 (by simp)
    cases z with
    | none => contradiction
    | some u =>
      rw [List.length_cons] at l
      have j : Supplies F rnk (i+1) s := by
        intro k b
        have e := v (k+1) (by simpa)
        rw [List.getElem_cons_succ,show i+(k+1)=i+1+k by omega] at e
        exact e
      change rnk i = u.val F at p
      rw [digits,plus_value,digit_value _ (by omega),p,a (by omega) j,cnfVal,opow_add,
        u.val_eps h]

theorem move_rank (h : Jumps T F) (l : q.legal)
    {k : Fin s.length → Mixed}
    (v : ∀ i, (k i).legal ∧ At F s[i.val] ((k i).rank (stage F j))) :
    (Mixed.move p q s.length k (digits s.length 0 s)).rank (stage F j) =
      sectionAfter (stage F j) (p.rank (stage F j)) (q.rank (stage F j)) (cnfVal F s) := by
  have J := support h j
  rw [move_eq (Mixed.exact J _ l) (fun i => Mixed.exact J _ (v i).1)]
  congr 1
  apply digits_value h (by simp)
  intro i b
  simpa only [Nat.zero_add,Function.comp_apply,fill,dif_pos b,Mixed.rank] using
    (v ⟨i,b⟩).2

#print axioms digits_scope
#print axioms digits_value
#print axioms move_rank

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
