import LogicUnity.CrossRepo.RankWidthFive

/-!
# A stable five-row tape of width five at epsilon zero

A transient copying the first successor produces a limit row and a
second transient. Two more copies leave precisely the two-row
epsilon operation on the one-link tape, raised by one row.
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

def seed : Pat := stem ++ [nodeRow 0 4,([2,3,4,5,6],2)]

def first : Pat := stem ++ [nodeRow 0 4,nodeRow 4 5,([0,1,2,4,5,6,7],3)]

def second : Pat := stem ++ [nodeRow 0 4,nodeRow 4 5,([4,5,6,7],1),([4,5,6,7,8],2)]

def tip : Pat := [nodeRow 3 4]

def target : Pat := inflate stem (Above.leaf ++ Product.advance tip)

theorem seed_steps : Raw.case seed=.M ∧ M seed=some first ∧
    Raw.case first=.M ∧ M first=some second ∧
    Raw.case second=.M ∧ M second=some target := by decide

theorem seed_valid : Valid seed := valid_iff_syntax.mpr (by decide)

theorem seed_stable : Stable seed := stable_of_local (by decide)

theorem seed_width : Width 5 seed := by unfold Width;decide

theorem end_omega : endHeight ω = ε₀ := by
  rw [end_spec le_rfl]
  have s := isNormal_opow (a:=(ω:O)) one_lt_omega0
  apply le_antisymm
  · exact nfp_le_fp s.monotone (Order.succ_le_iff.mpr (omega0_lt_epsilon 0)) (eps_range 0).le
  rw [epsilon_eq_deriv,deriv_zero_right]
  exact nfp_le_fp s.monotone zero_le (nfp_fp s _).le

theorem tip_rank : Tape tip ω := by
  have h := RankLinked.empty.first
  rw [one_mul] at h
  exact h

theorem target_rank : HasRankRaw target ε₀ := by
  have t := tip_rank.advance le_rfl
  rw [end_omega] at t
  have h : Isolated (Above.leaf ++ Product.advance tip) :=
    isolated_append leaf_solid.iso (fun r m => (t.linked r m).shell)
  have v : Valid (base++(Above.leaf ++ Product.advance tip)) := by
    rw [←List.append_assoc]
    exact t.valid
  have r : HasRankRaw (base++(Above.leaf ++ Product.advance tip)) ε₀ := by
    rw [←List.append_assoc]
    exact t.rank
  have g := add_isolated (U:=stem) leaf_solid.ok leaf_solid.st v h leaf_solid.rank r
  have e : 1+ε₀ = ε₀ := by
    have a := add_omega0_opow ((one_lt_omega0.trans (omega0_lt_epsilon 0)).trans_eq (eps_range 0).symm)
    rwa [eps_range 0] at a
  rw [e] at g
  exact g

theorem seed_rank : HasRankRaw seed ε₀ := by
  obtain ⟨a,b,c,d,e,f⟩ := seed_steps
  exact .trans a b (.trans c d (.trans e f target_rank))

theorem width_five_lower : ε₀ ≤ narrowSup 5 :=
  le_csSup ⟨_,narrow_upper 5⟩ ⟨_,seed_valid,seed_stable,seed_width,seed_rank⟩

theorem strict_five : linkedSup 5 < narrowSup 5 := by
  rw [below_six (by decide : 5<6)]
  exact (one_lt_omega0.trans (omega0_lt_epsilon 0)).trans_le width_five_lower

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.seed_steps
#print axioms LogicUnity.CrossRepo.RankWidth.seed_valid
#print axioms LogicUnity.CrossRepo.RankWidth.seed_stable
#print axioms LogicUnity.CrossRepo.RankWidth.seed_width
#print axioms LogicUnity.CrossRepo.RankWidth.end_omega
#print axioms LogicUnity.CrossRepo.RankWidth.tip_rank
#print axioms LogicUnity.CrossRepo.RankWidth.target_rank
#print axioms LogicUnity.CrossRepo.RankWidth.seed_rank
#print axioms LogicUnity.CrossRepo.RankWidth.width_five_lower
#print axioms LogicUnity.CrossRepo.RankWidth.strict_five
