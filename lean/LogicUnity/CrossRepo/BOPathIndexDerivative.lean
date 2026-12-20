import LogicUnity.CrossRepo.BOPathIndexFixed

/-!
# Two more rows for the next derivative

For any step with epsilon-valued normal function F, one return row
and one link turn the step into the corresponding step for deriv F.
The new segment begins with the old segment.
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

open Order (IsNormal)


def upgrade (T : ℕ → Pat) := capStep (feed T)

theorem Advances.feeds (s : Advances T F) (h : Block U (F a)) (l : 0<U.length) (n : ℕ) :
    Block (sequence U (feed T (slot U)) n) (F (walkIndex F a n)) := by
  induction n with
  | zero => rw [sequence_zero];exact h
  | succ n ih =>
    rw [s.toSegment.feed.repeat_step l,walk_next]
    exact s.feed_rank ih (by simp only [sequence,List.length_append];omega)

theorem Advances.upgrade (s : Advances T F) (e : EpsilonRange F) :
    Advances (Product.upgrade T) (deriv F) := by
  refine ⟨s.toSegment.feed.cap,isNormal_deriv F,?_⟩
  intro U a h l
  have u : Block U (F (deriv F a)) := by rwa [deriv_fp s.normal]
  have limit : (⨆ m : ℕ, F (walkIndex F (deriv F a) (2^(m+1))))=deriv F (a+1) := by
    rw [dyadic_subseq (f:=fun n=>F (walkIndex F (deriv F a) n))
      (s.normal.monotone.comp (e.strict _).monotone),←s.normal.map_iSup bddAbove_of_small,
      e.fix s.normal,deriv_fp s.normal]
  rw [Product.upgrade,cap_eq,←limit]
  exact Block.close (s.feed_rank u l) (s.toSegment.feed.pos (slot_gt l))
    (fun m=>s.feeds u l (2^(m+1)))

theorem upgrade_eq (T : ℕ → Pat) (j : ℕ) :
    upgrade T j=T j++[back j (j+(T j).length),nodeRow j (j+(T j).length+1)] := by
  simp [upgrade,capStep,feed,Nat.add_assoc]

theorem upgrade_len (T : ℕ → Pat) (j : ℕ) : (upgrade T j).length=(T j).length+2 := by
  rw [upgrade_eq];simp

theorem upgrade_prefix (T : ℕ → Pat) (j : ℕ) : T j <+: upgrade T j := by
  rw [upgrade_eq]; exact List.prefix_append ..


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Advances.feeds
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Advances.upgrade
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.upgrade_eq
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.upgrade_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.upgrade_prefix
