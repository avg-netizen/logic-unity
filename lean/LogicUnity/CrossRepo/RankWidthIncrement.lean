import LogicUnity.CrossRepo.RankWidthExecution
import LogicUnity.CrossRepo.RankWidthPlacement

/-!
# An epsilon-zero increment at width five

Over a prefix beginning with two successors, one more row of length
five gives a ranked extension of cost at least epsilon zero whenever
the new rank exists. No assumption is made about the later rows of
the prefix.
-/

namespace LogicUnity.CrossRepo.RankWidth
open BOPath BOPath.Above BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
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


variable {pivot : ℕ} {z e : O} {φ F G : O → O} {T : ℕ → Pat}

variable {α β : O}

open Order (IsNormal)
open RankLinked

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RawStablePrefixAccess
variable {f : ℕ → O}
open RawCompletionPrefix RawPersistentPrefix

theorem epsilon_tape : Tape (Product.advance tip) ε₀ := by
  have t := tip_rank.advance le_rfl
  rwa [end_omega] at t

theorem raised_final (D : Pat) :
    finalTape (front++D) =
      raise [] (nodeRow 0 4::D) (Product.advance tip) := by
  simp [finalTape,front,raise,Product.lay,Product.advance,closeAt,tip,slot,
    relabel,control,nodeRow,stub,mapRow,jump,sh,stem,base,Above.leaf]
  omega

theorem final_valid (v : Valid P) (s : Stable P) (h : front <+: P) :
    Valid (finalTape P) :=
  M_valid (M_valid (M_valid (push_valid v h) (push_move s h))
    (opened_move s h)) (middle_move s h)

theorem push_increment (h : front <+: P) (p : AtRank P a)
    (r : HasRankRaw (push P) b) : a+ε₀ ≤ b := by
  have y : AtRank (finalTape P) b :=
    ⟨final_valid p.valid p.stable h,final_stable p.stable,(push_rank_iff p.stable h).mp r⟩
  obtain ⟨D,rfl⟩ := h
  rw [raised_final] at y
  have t : Mark [] (nodeRow 0 4::D) := ⟨D,rfl⟩
  have j : AtRank (stem++([]++(nodeRow 0 4::D))) a := by
    simpa only [front,List.append_assoc,List.singleton_append,List.nil_append] using p
  exact (adds epsilon_tape t j y).add (one_lt_omega0.trans (omega0_lt_epsilon 0))

theorem push_gain (h : front <+: P) (p : AtRank P a) (r : HasRankRaw (push P) b) :
    AtRank (push P) b ∧ a+ε₀ ≤ b :=
  ⟨⟨push_valid p.valid h,push_stable p.stable h,r⟩,push_increment h p r⟩

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.epsilon_tape
#print axioms LogicUnity.CrossRepo.RankWidth.raised_final
#print axioms LogicUnity.CrossRepo.RankWidth.final_valid
#print axioms LogicUnity.CrossRepo.RankWidth.push_increment
#print axioms LogicUnity.CrossRepo.RankWidth.push_gain
