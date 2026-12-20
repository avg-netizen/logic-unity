import LogicUnity.CrossRepo.BOPathIndexLevels

/-!
# Using the BO block itself as the Veblen index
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


theorem core_absorbs (l : b < coreBound) : veblen b coreBound = coreBound := by
  refine le_antisymm ?_ (right_le_veblen _ _)
  have e := hasRankRaw_unique BOCalibrationEndpoint.bo_rank_exact_fundamental_gains
    HeightWilkenTrace.rank_coreBound
  nth_rw 1 [←e]
  rw [(isNormal_veblen b).map_iSup bddAbove_of_small]
  exact Ordinal.iSup_le fun j=> (Notation.veblen_lt l
    ((Notation.gain_lt j).trans (Notation.window_lt j))).le

theorem core_veblen : veblen coreBound 0=coreBound := by
  have p := zero_lt_one.trans strong
  obtain ⟨x,e⟩ := (mem_range_veblen p.ne').mpr (fun _ l=>core_absorbs l)
  exact le_antisymm (((isNormal_veblen coreBound).monotone (show 0≤x from zero_le)).trans_eq e)
    (left_le_veblen _ _)

theorem core_add (l : b < coreBound) : b+coreBound=coreBound := by
  have w := core_absorbs (zero_lt_one.trans strong)
  rw [veblen_zero_apply] at w
  have r := add_omega0_opow (show b < (ω:O)^coreBound by rwa [w])
  rwa [w] at r

def coreStep := higher factorRows epsStep

theorem core_step : Advances coreStep (veblen coreBound) := by
  have w := factor_block.veblen_step
  rw [core_add strong] at w
  exact w

theorem at_core : Block factorRows (veblen coreBound 0) := core_veblen.symm ▸ factor_block

theorem core_level (k : Block V b) :
    Block (factorRows++placed coreStep V (slot factorRows)) (veblen coreBound b) := by
  simpa using core_step.index k at_core (by decide)

theorem core_start :
    Block (factorRows++coreStep (slot factorRows)) (veblen coreBound 1) := by
  simpa using core_step.step at_core (by decide)

theorem core_tape :
    stem++(factorRows++coreStep (slot factorRows)) = BOGainLimit.gainLimit ++
      [([3,4,9,10],1),nodeRow 9 10,([3,4,9,11,12],2),nodeRow 9 12,
       nodeRow 11 13,([11,13,14,15],1),([11,13,14,15,16],2),
       ([14,15,16,17],1),nodeRow 15 17] := by decide

theorem core_level_bound : veblen coreBound coreBound ≤ allRankSup :=
  below_all (core_level factor_block).root.valid (core_level factor_block).rank


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.core_absorbs
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.core_veblen
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.core_add
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.core_step
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.at_core
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.core_level
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.core_start
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.core_tape
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.core_level_bound
