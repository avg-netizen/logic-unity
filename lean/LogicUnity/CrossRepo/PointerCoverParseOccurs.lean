import LogicUnity.CrossRepo.PointerCoverParseTrim

/-!
# Every used child survives elimination of the pointer addresses
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
variable {s v : Events} {e : Event} {kids : Fin d → Mixed} {xs : List ℕ}
variable {B D : Pat} {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}
open Script
variable {a b c : Four}

/-- Occurrences contributing a variable, excluding the constant exponent
of a loop, which counts letters independently of their values. -/
def occurs (i : ℕ) : Script → Prop
  | .nil => False
  | .say j => j = i
  | .seq s t => occurs i s ∨ occurs i t
  | .loop s _ => occurs i s

theorem occurs_live {t : Script} (v : occurs i t) : t.live = true := by
  induction t with
  | nil => contradiction
  | say => rfl
  | seq s t h k =>
    rw [live,Bool.or_eq_true]
    exact Or.imp h k v
  | loop _ _ h _ => exact h v

theorem occurs_select (h : i ≠ j) (s : Script) :
    occurs i (select j false s) ↔ occurs i s := by
  induction s with
  | nil => rfl
  | say p =>
    by_cases z : p = j
    · subst p; simp [select,occurs,Ne.symm h]
    simp [select,occurs,z]
  | seq s t a b => simp only [select,occurs,a,b]
  | loop _ _ a _ => exact a

theorem occurs_process (h : i ≠ j) (t x : Script) :
    occurs i (process j x t) ↔ occurs i x ∨ occurs i t := by
  induction t generalizing x with
  | nil => simp [process,occurs]
  | say p =>
    simp only [process]
    split
    · subst p; simp [occurs,Ne.symm h]
    rfl
  | seq s t a b => simp only [process,b,a,occurs,or_assoc]
  | loop s t a _ =>
    simp only [process]
    split
    · split <;> simp only [occurs,occurs_select h]
    exact a _

theorem occurs_read (h : i < j) (w : Word) :
    occurs i (read j w) ↔ i ∈ w := by
  induction w generalizing j with
  | nil => simp [Script.read,occurs]
  | cons l w a =>
    rw [Script.read,occurs_process h.ne,occurs,a (by omega),List.mem_cons,eq_comm (a := l)]

#print axioms occurs_live
#print axioms occurs_select
#print axioms occurs_process
#print axioms occurs_read

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
