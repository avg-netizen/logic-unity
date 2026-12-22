import LogicUnity.CrossRepo.PointerCoverLayoutShift

/-!
# The compiled blocks realize exactly the literal E copies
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

variable {o : ℕ}

theorem write_shift (h : Full d D) (g : 3 ≤ o) (s u t w : Word) :
    write o D d ((s++u) ++ t.map (sh (d+s.length) u.length)) (w.map (sh (d+s.length) u.length)) =
    BOPath.Above.liftAt (o+width D d s) (width D d u) (write o D d (s++t) w) := by
  induction w generalizing t with
  | nil => rfl
  | cons p w ih =>
    rw [List.map_cons,write,write,lift_append,emit_shift h g]
    congr 1
    simpa only [List.map_append,List.map_singleton,List.append_assoc] using ih (t++[p])

theorem write_gap (h : Full d D) (g : 3 ≤ o) (s u t : Word) :
    write o D d (s++u) (t.map (sh (d+s.length) u.length)) =
    BOPath.Above.liftAt (o+width D d s) (width D d u) (write o D d s t) := by
  simpa only [List.map_nil,List.append_nil] using write_shift h g s u [] t

theorem widths (D : ℕ → Pat) (d : ℕ) (s t : Word) (n : ℕ) :
    width D d (RawPointerWords.blocks (d+s.length) t n) = width D d t * n := by
  induction n with
  | zero => simp [RawPointerWords.blocks]
  | succ n ih =>
    rw [RawPointerWords.blocks,width_cat,ih,width_shift _ _ (by omega),Nat.mul_succ]

theorem write_copies (h : Full d D) (g : 3 ≤ o) (s t : Word) (n : ℕ) :
    write o D d s (RawPointerWords.blocks (d+s.length) t n) =
    RawTransientClosure.copies (o+width D d s) (write o D d s t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := write_gap h g s (RawPointerWords.blocks (d+s.length) t n) t
    rw [RawPointerAccessible.blocks_len,widths] at e
    rw [RawPointerWords.blocks,write_cat,ih,e,RawTransientClosure.copies,write_len]
    rfl

theorem body_copies (h : Stock d D r) (s t : Word) (n : ℕ) :
    body 3 D d (s ++ RawPointerWords.blocks (d+s.length) t n) =
    repeats (body 3 D d s) (write 3 D d s t) n := by
  rw [body_cat,write_copies h.full le_rfl,repeats,body_point]

theorem root_empty (D : ℕ → Pat) (d p : ℕ) (l : p < d) : body 3 D d [p] = D p := by
  simpa only [List.nil_append,show body 3 D d [] = [] by rfl,List.length_nil,
    BOPath.Above.stack,show Lift 0 (D p)=D p from lift_id 3 _] using
      body_atom (D:=D) (w:=[]) l

#print axioms write_shift
#print axioms body_copies
#print axioms root_empty

end
end LogicUnity.CrossRepo.PointerCover.Stack
