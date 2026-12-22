import LogicUnity.CrossRepo.PointerCoverSweep

/-!
# Finite expressions for products, powers and cut calls
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000

variable [Flow X] {x y z : X}
open Flow
open Act
variable {i j p : ℕ} {ρ σ : ℕ → X}

/-- Each exponent is itself an expression. Its letters all count as one.
This gives a finite syntax with no ordinal constants. -/
inductive Script where
  | nil
  | say (p : ℕ)
  | seq (s t : Script)
  | loop (s a : Script)
  deriving DecidableEq, Repr

namespace Script
variable {s t a : Script}

def size : Script → K
  | nil => 0
  | say _ => 1
  | seq s t => size s + size t
  | loop s a => size s * ω^(size a)

def eval (ρ : ℕ → X) : Script → X
  | nil => e
  | say p => ρ p
  | seq s t => cat (eval ρ s) (eval ρ t)
  | loop s a => up (eval ρ s) (size a)

theorem eval_one (t : Script) : eval (fun _ => (1:K)) t = size t := by
  induction t with
  | nil | say => rfl
  | seq s t h k => rw [eval,h,k];rfl
  | loop s a h _ => rw [eval,h,up,rep_ord];rfl

def live : Script → Bool
  | nil => false
  | say _ => true
  | seq s t => live s || live t
  | loop s _ => live s

theorem dead (s : Script) : s.live = false ↔ size s = 0 := by
  induction s with
  | nil | say => simp [size,live]
  | seq s t h k => simp [size,live,h,k]
  | loop s a h _ => simp [size,live,h,opow_ne_zero _ omega0_ne_zero]

theorem pos (h : s.live = true) : 0 < s.size :=
  pos_iff_ne_zero.mpr fun e => Bool.false_ne_true (((dead s).mpr e).symm.trans h)

/-- Keep only the occurrences of cut i, or erase exactly these occurrences. -/
def select (i : ℕ) (b : Bool) : Script → Script
  | nil => nil
  | say p => if (p == i) = b then say p else nil
  | seq s t => seq (select i b s) (select i b t)
  | loop s a => loop (select i b s) a

def liftAt (i : ℕ) (ρ : ℕ → X) (p : ℕ) : Act X :=
  if p = i then jump else push (ρ p)

theorem measured (t : Script) (i : ℕ) (ρ : ℕ → X) :
    Profile (eval (liftAt i ρ) t) (size (select i true t)) (eval ρ (select i false t)) := by
  induction t with
  | nil =>
    change Profile e 0 e
    have id : push (e : X) = e := Act.ext fun _ => finish _
    exact id ▸ profile_push (e : X)
  | say p =>
    by_cases q : p = i
    · simpa [select,eval,size,liftAt,q] using (profile_jump (X:=X))
    simpa [select,eval,size,liftAt,q] using profile_push (ρ p)
  | seq s t h k => exact h.seq k
  | loop s a h _ =>
    simp only [select,eval,size,up]
    by_cases p : a.size = 0
    · rw [p,opow_zero,mul_one,rep_one,rep_one];exact h
    exact h.iter (isSuccLimit_opow_left isSuccLimit_omega0 p)

end Script

#print axioms Script.eval_one
#print axioms Script.dead
#print axioms Script.measured

end
end LogicUnity.CrossRepo.PointerCover.Stack
