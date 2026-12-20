import LogicUnity.CrossRepo.BOPathIndexOrbit

/-!
# Four more rows enumerate fixed points of the diagonal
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


def raise (T : ℕ → Pat) := capStep (moving T)

theorem raise_len (T : ℕ → Pat) (j : ℕ) : (raise T j).length=(T j).length+4 := by
  rw [raise,capStep,List.length_append,moving_len]
  rfl

theorem Advances.orbit_rank (s : Advances T F) (e : EpsilonRange F)
    (h : Block U x) (m : x ∈ Set.range F) (l : 0<U.length) (n : ℕ) :
    Block (sequence U (moving T (slot U)) n) (orbit F x n) := by
  induction n with
  | zero => rw [sequence_zero];exact h
  | succ n ih =>
    have y : orbit F x n ∈ Set.range F := by
      cases n with
      | zero => exact m
      | succ i => rw [orbit_next];exact step_range s.normal _
    obtain ⟨b,w⟩ := y
    rw [orbit_next,←w,s.toSegment.moving.repeat_step l]
    rw [←w] at ih
    exact s.moving_rank e ih (by simp only [sequence,List.length_append];omega)

theorem Advances.raise (s : Advances T F) (e : EpsilonRange F) :
    Advances (Product.raise T) (deriv (line F)) := by
  refine ⟨s.toSegment.moving.cap,isNormal_deriv _,?_⟩
  intro U a h l
  have v := s.normal
  have m := line_range v (deriv (line F) a)
  rw [deriv_fp (line_normal v e)] at m
  have b := s.orbit_rank e h m l
  have one := b 1
  rw [s.toSegment.moving.repeat_step l 0,sequence_zero] at one
  rw [Product.raise,cap_eq,←orbit_deriv v e a]
  exact Block.close one (s.toSegment.moving.pos (slot_gt l)) (fun _=>b _)


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.raise_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Advances.orbit_rank
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Advances.raise
