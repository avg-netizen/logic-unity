import LogicUnity.CrossRepo.BOPathProductSelfLimit

/-!
# Two rows reach the next epsilon number

Take the self-copying row, then link to it. Every positive
child repeats precisely that row a power of two times.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


theorem slot_add (U V : Pat) : slot (U++V) = slot U+V.length := by simp [slot];omega

theorem sequence_zero (U V : Pat) : sequence U V 0=U := by simp [sequence,RawTransientClosure.copies]

theorem sequence_step (U V : Pat) (n : ℕ) :
    sequence U V (n+1)=sequence U V n++liftAt (slot U) (V.length*n) V := by
  simp [sequence,RawTransientClosure.copies,liftAt]

theorem sequence_slot (U V : Pat) (n : ℕ) :
    slot (sequence U V n)=slot U+V.length*n := by rw [sequence,slot_add,copies_len]

theorem copy_stub (l : 4 < j) (d : ℕ) :
    mapRow (sh j d) (stub j)=stub (j+d) := by
  simp [mapRow,stub,sh,show 3 < j by omega,l]
  omega

theorem stubs (h : Block U a) (n : 0 < U.length) (k : ℕ) :
    Block (sequence U [stub (slot U)] k) (diagonalHeight a k) := by
  induction k with
  | zero => rw [sequence_zero];exact h
  | succ k ih =>
    have sz : 0 < (sequence U [stub (slot U)] k).length := by
      simp only [sequence,List.length_append];omega
    have r := ih.diagonal_rank sz
    rw [diagonal,sequence_slot] at r
    rw [sequence_step,diagonal_next]
    simpa only [liftAt,List.map_singleton,copy_stub (by rw [slot_eq];omega : 4 < slot U)] using r

def advance (U : Pat) := closeAt U [stub (slot U)]

theorem Block.advance (h : Block U a) (l : ω ≤ a) : Block (Product.advance U) (endHeight a) := by
  have n : 0<U.length := by
    by_contra! e
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero e)
    exact one_lt_omega0.not_ge (l.trans_eq (hasRankRaw_unique h.rank unit.rank))
  rw [←diagonal_end l,←dyadic_subseq (diagonal_strict (one_lt_omega0.trans_le l)).monotone]
  exact Block.close (U:=U) (V:=[stub (slot U)]) (h.diagonal_rank n) (by simp)
    (fun m=>stubs h n (2^(m+1)))

theorem Block.next (h : Block U (ε_ a)) : Block (Product.advance U) (ε_ (a+1)) :=
  (end_epsilon a) ▸ h.advance (omega0_lt_epsilon _).le

theorem next_tape :
    stem++advance factorRows = BOGainLimit.gainLimit++[([3,4,9,10],1),nodeRow 9 10] := by decide

theorem next_block : Block (advance factorRows) (ε_ (coreBound+1)) :=
  core_end ▸ factor_block.advance ((omega0_lt_epsilon 0).trans Series.core_large).le

theorem next_rank :
    HasRankRaw (BOGainLimit.gainLimit++[([3,4,9,10],1),nodeRow 9 10]) (ε_ (coreBound+1)) :=
  next_tape ▸ next_block.rank


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.slot_add
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.sequence_zero
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.sequence_step
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.sequence_slot
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.copy_stub
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.stubs
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.advance
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.next
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.next_tape
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.next_block
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.next_rank
