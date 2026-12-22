import LogicUnity.CrossRepo.PointerCoverParseRows

/-!
# One finite block determines the entire mixed language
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
variable {α : Type} {x : α}
variable {R : Reader}

/-- Complete a finite block at slot 5 by shifting it. No property of its
values at positions below 5 is used for compilation. -/
def extendBase (B : Pat) (i : ℕ) : Pat := liftAt 5 (i-5) B

def Agree (T L : ℕ → Pat) := ∀ ⦃j⦄, 4 < j → T j = L j

theorem stored (g : Product.Segment T) : Agree T (extendBase (T 5)) :=
  fun _ h => shift_five g h

theorem Agree.segment (v : Agree T L) (g : Product.Segment T) : Product.Segment L where
  head j h := v h ▸ g.head j h
  shift j h c d z i := by
    rw [← v h,← v (show 4 < j+i by omega)]
    exact g.shift _ h _ d z i

theorem Agree.jumps (v : Agree T L) (g : Jumps T F) : Jumps L F where
  toSegment := v.segment g.toSegment
  normal := g.normal
  eps := g.eps
  step := by
    intro U z a b c
    rw [← v (slot_gt c)]
    exact g.step a b c

theorem Agree.large (v : Agree T L) : Agree (largeRows T) (largeRows L) := by
  intro j h
  simp only [largeRows,capStep,movePosition,Product.attach,v h]

theorem Agree.base (v : Agree T L) (P Q : Pat) :
    Agree (baseStep T P Q) (baseStep L P Q) := by
  intro j h
  simp only [baseStep,inscribe,Product.attach,v h]

theorem Agree.rows (v : Agree T L) (p : Mixed) : p.rows T = p.rows L := by
  induction p generalizing T L with
  | seed => rfl
  | raise p ih => exact ih v.large
  | move p q d kids w a b c =>
    have r := v.base (p.rows L) (q.rows L)
    have z : 4 < slot (p.rows L) := slot_gt (lt_of_lt_of_le (by decide) (rows_bound L p))
    have j : 4 < slot (firstRows L (p.rows L) (q.rows L)) := by
      apply slot_gt
      rw [start_len]
      omega
    have l : fill [] (fun i => (kids i).rows T) = fill [] (fun i => (kids i).rows L) :=
      congrArg (fill []) (funext fun i => c i v)
    rw [Mixed.rows,Mixed.rows,a v,b v,l]
    simp only [following,r z]
    unfold firstRows at j
    simp only [indexed,placed,r j]

theorem Agree.tape (v : Agree T L) (p : Mixed) : p.tape T = p.tape L :=
  congrArg (stem ++ ·) (v.rows p)

#print axioms stored
#print axioms Agree.jumps
#print axioms Agree.rows
#print axioms Agree.tape

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
