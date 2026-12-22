import LogicUnity.CrossRepo.PointerCoverNormalShape

/-!
# Normalizing preserves printability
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

theorem PrintableSum.leading_ok (h : PrintableSum i s) : Printable i (leading s) := by
  cases s with
  | nil => trivial
  | cons hd s =>
    obtain ⟨o,f⟩ := hd
    cases o
    · contradiction
    exact h.1

theorem Printable.collapse_ok (l : i ≤ j) (u : Printable j a) (v : Printable j b)
    (w : PrintableSum j s) : Printable i (collapse j a b s) := by
  simp only [collapse]
  split
  · exact v.lower l
  split
  · exact w.leading_ok.lower l
  exact ⟨l,u,v,w⟩

theorem tidy_print (k : ℕ) :
    (∀ i u, Expr.wt u < k → Printable i u → Printable i (tidy u)) ∧
    (∀ i s, cnfWt s < k → PrintableSum i s → PrintableSum i (tidySum s)) := by
  induction k with
  | zero => exact ⟨fun _ _ l => (Nat.not_lt_zero _ l).elim,fun _ _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ k ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro i u l h
      cases u with
      | seed => trivial
      | move j a b s =>
        rw [Expr.wt] at l
        exact Printable.collapse_ok h.1 (p j a (by omega) h.2.1)
          (p j b (by omega) h.2.2.1) (q j s (by omega) h.2.2.2)
    intro i s l h
    cases s with
    | nil => trivial
    | cons hd s =>
      obtain ⟨z,f⟩ := hd
      cases z with
      | none => contradiction
      | some u =>
        rw [cnfWt] at l
        exact ⟨p i u (by omega) h.1,q i s (by omega) h.2⟩

theorem Printable.tidy_ok (a : Printable i u) : Printable i (tidy u) :=
  (tidy_print (u.wt+1)).1 _ _ (Nat.lt_succ_self _) a

theorem form_printable (a : p.legal) : Printable 0 (form p) :=
  (toExpr_printable a 0).tidy_ok

#print axioms Printable.collapse_ok
#print axioms Printable.tidy_ok
#print axioms form_printable

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
