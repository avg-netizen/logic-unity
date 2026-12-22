import LogicUnity.CrossRepo.PointerCoverParseMeasure

/-!
# The depth bound can include every declared slot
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

/-- A bound on the nested raises in the original syntax, even on children
that the word never uses. -/
def Bounded : ℕ → Mixed → Prop
  | _, .seed => True
  | n, .raise p => 0 < n ∧ Bounded (n-1) p
  | n, .move p q _ kids _ =>
    Bounded n p ∧ Bounded n q ∧ ∀ i, Bounded n (kids i)

theorem Bounded.depth (h : Bounded n p) : p.depth ≤ n := by
  induction p generalizing n with
  | seed => exact Nat.zero_le n
  | raise p a =>
    obtain ⟨u,v⟩ := h
    have := a v
    rw [cap_raise]
    omega
  | move p q d kids w a b c =>
    obtain ⟨u,v,l⟩ := h
    exact (cap_move ..).mpr ⟨a u,b v,fun i _ => c i (l i)⟩

def keep (w : Word) (kids : Fin d → Mixed) (i : Fin d) : Mixed :=
  if i.val ∈ w then kids i else .seed

theorem keep_events (w : Word) (kids : Fin d → Mixed) :
    events (keep w kids) w = events kids w := by
  apply List.map_congr_left
  intro i h
  unfold event
  split
  · simp only [keep,h,if_true]
  rfl

def prune : Mixed → Mixed
  | .seed => .seed
  | .raise p => .raise (prune p)
  | .move p q d kids w =>
    .move (prune p) (prune q) d (keep w (fun i => prune (kids i))) w

theorem prune_legal (a : p.legal) : (prune p).legal := by
  induction p with
  | seed => trivial
  | raise _ h => exact h a
  | move p q d kids w x y z =>
    obtain ⟨b,c,l,v⟩ := a
    refine ⟨x b,y c,?_,v⟩
    intro i
    unfold keep
    split
    · exact z i (l i)
    trivial

theorem prune_rows (p : Mixed) (T : ℕ → Pat) : (prune p).rows T = p.rows T := by
  induction p generalizing T with
  | seed => rfl
  | raise p h => exact h (largeRows T)
  | move p q d kids w a b c =>
    rw [prune,following_eq,keep_events,← following_eq]
    simp only [Mixed.rows,a,b,c]

theorem prune_bounded (a : p.depth ≤ n) : Bounded n (prune p) := by
  induction p generalizing n with
  | seed => trivial
  | raise p h =>
    rw [cap_raise] at a
    exact ⟨by omega,h (by omega)⟩
  | move p q d kids w x y z =>
    obtain ⟨b,c,l⟩ := (cap_move ..).mp a
    refine ⟨x b,y c,?_⟩
    intro i
    unfold keep
    split
    · rename_i u
      exact z i (l i u)
    trivial

def reduce (p : Mixed) := prune (trim p)

theorem reduce_tape (p : Mixed) (T : ℕ → Pat) : (reduce p).tape T = p.tape T := by
  rw [reduce,Mixed.tape,prune_rows,trim_rows];rfl

theorem reduce_bounded (h : p.legal) (a : p.grade ≤ n + 1) : Bounded n (reduce p) :=
  prune_bounded ((trim_depth h).trans_le (by omega))

#print axioms Bounded.depth
#print axioms prune_legal
#print axioms prune_rows
#print axioms prune_bounded
#print axioms reduce_tape
#print axioms reduce_bounded

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
