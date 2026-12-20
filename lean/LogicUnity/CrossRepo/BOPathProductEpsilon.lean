import LogicUnity.CrossRepo.BOPathProductIteration

/-!
# The next epsilon point above a linked block

For every base at least ω the least fixed point of the base power
function above 1 is the first epsilon number strictly above the base.
At BO the index of that next point is C + 1.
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


open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


theorem over_base (l : 1 < a) : a < endHeight a := by
  have t := iterate_lt_nfp (isNormal_opow l).strictMono
    (a:=(1:O)) (by simpa using l) 1
  simpa [endHeight] using t

theorem end_fixed (l : 1 < a) : a^endHeight a=endHeight a :=
  nfp_fp (isNormal_opow l) _

theorem at_epsilon (e : (ω:O)^x=x) (b : a < x) : a^x ≤ x := by
  have add : a+x=x := by
    have t := add_omega0_opow (show a < (ω:O)^x by rwa [e])
    rwa [e] at t
  have m : a*x ≤ x := by
    calc
      a*x ≤ ω^a*(ω:O)^x := by rw [e]; exact mul_le_mul_left (right_le_opow _ one_lt_omega0) _
      _ = x := by rw [←opow_add,add,e]
  calc
    a^x ≤ ((ω:O)^a)^x := opow_le_opow_left _ (right_le_opow _ one_lt_omega0)
    _ = (ω:O)^(a*x) := (opow_mul ..).symm
    _ ≤ x := ((isNormal_opow one_lt_omega0).monotone m).trans_eq e

theorem end_spec (l : ω ≤ a) :
    endHeight a = nfp (fun x : O=>(ω:O)^x) (Order.succ a) := by
  have g := one_lt_omega0.trans_le l
  have r := le_nfp (fun x : O=>(ω:O)^x) (Order.succ a)
  refine le_antisymm (nfp_le_fp (isNormal_opow g).monotone
    ((g.trans (Order.lt_succ _)).le.trans r)
    (at_epsilon (nfp_fp (isNormal_opow one_lt_omega0) _) (Order.succ_le_iff.mp r))) ?_
  exact nfp_le_fp (isNormal_opow one_lt_omega0).monotone
    (Order.succ_le_iff.mpr (over_base g)) ((opow_le_opow_left _ l).trans_eq (end_fixed g))

theorem core_epsilon : ε_ coreBound = coreBound := by
  change veblen 1 coreBound=coreBound
  refine le_antisymm ?_ (isNormal_veblen 1).strictMono.le_apply
  have e := hasRankRaw_unique BOCalibrationEndpoint.bo_rank_exact_fundamental_gains
    HeightWilkenTrace.rank_coreBound
  nth_rw 1 [← e]
  rw [(isNormal_veblen 1).map_iSup bddAbove_of_small]
  exact Ordinal.iSup_le fun j=> (Notation.veblen_lt strong
    ((Notation.gain_lt j).trans (Notation.window_lt j))).le

theorem core_end : endHeight coreBound = ε_ (coreBound+1) := by
  have l := (omega0_lt_epsilon 0).trans Series.core_large
  rw [end_spec l.le,←Order.succ_eq_add_one,epsilon_succ_eq_nfp,core_epsilon]

theorem epsilon_bound : ε_ (coreBound+1) ≤ allRankSup :=
  core_end ▸ factor_block.end_bound (by decide)


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.over_base
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.end_fixed
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.at_epsilon
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.end_spec
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.core_epsilon
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.core_end
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.epsilon_bound
