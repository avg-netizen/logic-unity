import LogicUnity.CrossRepo.PointerCoverEvaluate
import LogicUnity.CrossRepo.BOPathAboveRelocate

/-!
# Realize whole solid blocks at roots of an arbitrary word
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
variable {D : ℕ → Pat} {d a n i j p : ℕ} {r : ℕ → K}
variable {u v : Word}

def Stock (d : ℕ) (D : ℕ → Pat) (r : ℕ → K) := ∀ p < d, Solid (D p) (r p)


/-- Names below d select nonempty solid blocks. The other names address slots
of the word, with the first slot numbered d. The actual row address depends
on the lengths of all preceding blocks. -/
def cost (D : ℕ → Pat) (d p : ℕ) : ℕ := if p < d then (D p).length else 1

def width (D : ℕ → Pat) (d : ℕ) (w : Word) : ℕ := (w.map (cost D d)).sum

def Full (d : ℕ) (D : ℕ → Pat) := ∀ p < d, 0 < (D p).length
theorem Stock.full (h : Stock d D r) : Full d D := fun p l => (h p l).pos

variable {o : ℕ}

def addr (o : ℕ) (D : ℕ → Pat) (d : ℕ) (w : Word) (p : ℕ) := o + width D d (w.take (p-d))

def emit (o : ℕ) (D : ℕ → Pat) (d : ℕ) (s : Word) (p : ℕ) : Pat :=
  if p < d then BOPath.Above.liftAt o (width D d s) (D p)
  else [nodeRow (addr o D d s p) (o + width D d s)]

def write (o : ℕ) (D : ℕ → Pat) (d : ℕ) (s : Word) : Word → Pat
  | [] => []
  | p::w => emit o D d s p ++ write o D d (s++[p]) w

def body (o : ℕ) (D : ℕ → Pat) (d : ℕ) (w : Word) := write o D d [] w

@[simp] theorem width_zero : width D d [] = 0 := rfl

theorem width_cat (D : ℕ → Pat) (d : ℕ) (s t : Word) :
    width D d (s++t) = width D d s + width D d t := by simp [width]

theorem width_pos (h : Full d D) (p : 0 < w.length) : 0 < width D d w := by
  cases w with
  | nil => simp at p
  | cons q w =>
    have u : 0 < cost D d q := by
      unfold cost;split
      · exact h _ (by assumption)
      exact Nat.one_pos
    simp only [width,List.map_cons,List.sum_cons];omega

@[simp] theorem emit_len (D : ℕ → Pat) (d : ℕ) (s : Word) (p : ℕ) :
    (emit o D d s p).length = cost D d p := by
  unfold emit cost
  split <;> simp

@[simp] theorem write_len (D : ℕ → Pat) (d : ℕ) (s w : Word) :
    (write o D d s w).length = width D d w := by
  induction w generalizing s with
  | nil => rfl
  | cons p w ih => rw [write,List.length_append,emit_len,ih];rfl

@[simp] theorem body_len (D : ℕ → Pat) (d : ℕ) (w : Word) :
    (body o D d w).length = width D d w := write_len ..

theorem write_cat (D : ℕ → Pat) (d : ℕ) (s u v : Word) :
    write o D d s (u++v) = write o D d s u ++ write o D d (s++u) v := by
  induction u generalizing s with
  | nil => simp [write]
  | cons p u ih => simp only [List.cons_append,write,ih,List.append_assoc,List.nil_append]

theorem body_cat (D : ℕ → Pat) (d : ℕ) (s t : Word) :
    body o D d (s++t) = body o D d s ++ write o D d s t := by
  simp only [body,write_cat,List.nil_append]

theorem body_snoc (D : ℕ → Pat) (d : ℕ) (s : Word) (p : ℕ) :
    body o D d (s++[p]) = body o D d s ++ emit o D d s p := by simp [body_cat,write]

theorem body_point (D : ℕ → Pat) (d : ℕ) (w : Word) :
    point (body 3 D d w) = 3 + width D d w := by
  simp only [point,List.length_append,body_len,show base.length=2 by rfl]
  omega

theorem body_atom (l : p < d) :
    body 3 D d (w++[p]) = BOPath.Above.stack (body 3 D d w) (D p) := by
  rw [body_snoc,emit,if_pos l,BOPath.Above.stack,body_len]
  rfl

theorem body_link (D : ℕ → Pat) (d : ℕ) (s t : Word) :
    body 3 D d ((s++t)++[d+s.length]) =
      BOPath.Above.push (body 3 D d (s++t)) (point (body 3 D d s)) := by
  rw [body_snoc,emit,if_neg (by omega : ¬ d+s.length<d),BOPath.Above.push,
    addr,Nat.add_sub_cancel_left,List.take_left,body_point,body_point]

#print axioms body_atom
#print axioms body_link
#print axioms width_pos

end
end LogicUnity.CrossRepo.PointerCover.Stack
