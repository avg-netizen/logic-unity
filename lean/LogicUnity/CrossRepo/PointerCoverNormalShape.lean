import LogicUnity.CrossRepo.PointerCoverNormalSum

/-!
# The stage and child restrictions on printable normal forms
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

/- Stages can only increase along a branch. An amount can have no
unfilled exterior names because a legal word has all its links bound. -/
mutual
  def Printable (i : ℕ) : Expr → Prop
    | .seed => True
    | .move j a b s => i ≤ j ∧ Printable j a ∧ Printable j b ∧ PrintableSum j s
  def PrintableSum (i : ℕ) : Cnf → Prop
    | [] => True
    | (none,_)::_ => False
    | (some u,_)::t => Printable i u ∧ PrintableSum i t
end

theorem Printable.lower (e : Printable j u) (h : i ≤ j) : Printable i u := by
  cases u with
  | seed => trivial
  | move => exact ⟨h.trans e.1,e.2⟩

theorem PrintableSum.addOnto (a : PrintableSum i s) (b : PrintableSum i t)
    (z : Option Expr) (f : NONote) : PrintableSum i (cnfAddOnto z f t s) := by
  induction s with
  | nil => exact b
  | cons hd s ih =>
    obtain ⟨o,x⟩ := hd
    cases o with
    | none => contradiction
    | some u =>
      rw [cnfAddOnto]
      cases cmpOptExp (some u) x z f
      · exact b
      · exact ⟨a.1,ih a.2⟩
      · exact ⟨a.1,ih a.2⟩

theorem PrintableSum.add (a : PrintableSum i s) (b : PrintableSum i t) :
    PrintableSum i (cnfAdd s t) := by
  cases t with
  | nil => exact a
  | cons d t => exact a.addOnto b d.1 d.2

theorem PrintableSum.mul (a : PrintableSum i s) (f : NONote) :
    PrintableSum i (cnfMulPow s f) := by
  cases s with
  | nil => trivial
  | cons hd s =>
    obtain ⟨o,x⟩ := hd
    cases o with
    | none => contradiction
    | some u =>
      rw [cnfMulPow]
      split
      · exact ⟨a.1,trivial⟩
      exact a

theorem script_printable {k : Fin d → Expr} (h : ∀ j, Printable i (k j))
    (l : ∀ j, occurs j A → j < d) : PrintableSum i (scriptToCnf d k A) := by
  induction A with
  | nil => trivial
  | say j =>
    rw [scriptToCnf,dif_pos (l j rfl)]
    exact ⟨h _,trivial⟩
  | seq s t p q =>
    exact (p (fun j u => l j (.inl u))).add (q (fun j u => l j (.inr u)))
  | loop s t p _ => exact (p l).mul _

theorem toExpr_printable (h : p.legal) (i : ℕ) : Printable i (p.toExpr i) := by
  induction p generalizing i with
  | seed => trivial
  | raise p ih => exact (ih h (i+1)).lower (Nat.le_succ i)
  | move p q d kids w a b c =>
    obtain ⟨u,v,l,g⟩ := h
    rw [Mixed.toExpr]
    exact ⟨le_rfl,a u i,b v i,script_printable (fun j => c j (l j) i)
      (fun _ => bound_free (scoped_iff.mpr g))⟩

#print axioms PrintableSum.add
#print axioms script_printable
#print axioms toExpr_printable

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
