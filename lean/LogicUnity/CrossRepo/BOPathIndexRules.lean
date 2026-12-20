import LogicUnity.CrossRepo.BOPathProductNext

/-!
# Programs that advance a normal function by one index

A row segment starts at the next free owner j. Its first row is the
self-power instruction. It relabels uniformly under insertion above
address 4 and below j. These local conditions allow literal repetition.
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
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}

open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction

variable {T : ℕ → Pat} {F G : O → O}


structure Segment (T : ℕ → Pat) : Prop where
  head : ∀ j, 4 < j → ∃ R : Pat, T j=stub j :: R
  shift : ∀ j, 4 < j → ∀ c, 4 < c → c ≤ j → ∀ d, liftAt c d (T j)=T (j+d)

def Acts (T : ℕ → Pat) (F : O → O) (b : O) :=
  ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (F a) → 0 < U.length → Block (U++T (slot U)) (F (a+b))

structure Advances (T : ℕ → Pat) (F : O → O) : Prop extends Segment T where
  normal : Order.IsNormal F
  step : Acts T F 1

theorem Segment.pos (s : Segment T) (g : 4 < j) : 0 < (T j).length := by
  obtain ⟨Y,e⟩ := s.head j g
  simp [e]

theorem slot_gt (l : 0 < U.length) : 4 < slot U := by rw [slot_eq];omega

theorem Segment.repeat_step (s : Segment T) (l : 0 < U.length) (n : ℕ) :
    sequence U (T (slot U)) (n+1)=sequence U (T (slot U)) n ++
      T (slot (sequence U (T (slot U)) n)) := by
  have e := slot_gt l
  rw [sequence_step,sequence_slot,s.shift _ e _ e le_rfl]

theorem Segment.repeat_rank (s : Segment T) (r : Acts T F b) (h : Block U (F a))
    (l : 0 < U.length) (n : ℕ) :
    Block (sequence U (T (slot U)) n) (F (a+b*(n : O))) := by
  induction n with
  | zero => simpa [sequence_zero] using h
  | succ n ih =>
    rw [s.repeat_step l,Nat.cast_succ,mul_add_one,←add_assoc]
    exact r ih (by simp only [sequence,List.length_append];omega)

theorem Segment.close_rank (s : Segment T) (r : Acts T F b) (v : Order.IsNormal F)
    (h : Block U (F a)) (l : 0 < U.length) :
    Block (closeAt U (T (slot U))) (F (a+b*ω)) := by
  have d : (⨆ m : ℕ, F (a+b*((2^(m+1) : ℕ) : O)))=F (a+b*ω) := by
    rw [dyadic_subseq (f:=fun n : ℕ=>F (a+b*(n : O))) (by
      intro i j e
      exact v.monotone ((isNormal_add_right _).monotone
        (mul_le_mul_right (by exact_mod_cast e) _)))]
    rw [←v.map_iSup bddAbove_of_small,←Ordinal.add_iSup,←Ordinal.mul_iSup,iSup_natCast]
  rw [←d]
  exact Block.close (r h l) (s.pos (slot_gt l)) (fun m=>s.repeat_rank r h l (2^(m+1)))


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Segment.pos
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.slot_gt
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Segment.repeat_step
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Segment.repeat_rank
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Segment.close_rank
