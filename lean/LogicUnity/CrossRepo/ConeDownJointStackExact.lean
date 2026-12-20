import LogicUnity.CrossRepo.ConeDownJointStackHeight
import LogicUnity.CrossRepo.ConeDownGlobalDescent

/-!
# The exact BO rank
The comparison is uniform and in both directions. Each side is
computed on the original objects. In particular this does not
need a hypothesis on monotonicity of all raw calls.
-/

namespace LogicUnity.CrossRepo.ConeDownJointStack
open Ordinal
open O6Gain2 (E ep plus pow big)
open ConeBuchholzNCardinal
open ConeDownUniformLower (mem_fsN_exists psiN_mono)
open scoped Ordinal Cardinal
private abbrev O := Ordinal.{0}
variable {N i j k : ℕ} {a b u v x y : O}
open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open DotBuchholzReference (level index)
open DotConeCompactRank (height fundamentalTree Bheight)
open DotConeOwnerComposition
open ConeDownCrossLevelBridge (pendingK evalM evalM_zero_level evalM_pendingK_mono)
open ConeDownOpusObstruction (Down L H)
open BOCalibrationEndpoint (fundamentalGain)
open RawRankCutCertificates

theorem estimate : Estimate := ConeDownGlobalUniform.height_bound

theorem down_completed : Down := down estimate

theorem height_eq : Bheight = DotBuchholzReference.O := exact_height estimate

theorem rank_bo : HasRankRaw Named.bo DotBuchholzReference.O := exact_rank estimate

theorem stack_eq :
    (⨆ n : ℕ, nestN (n+1) 0 (capN (n+1))) = DotBuchholzReference.O := stack_sup estimate

theorem gain_limit_eq : BOGainSeriesValue.ν = DotBuchholzReference.O :=
  hasRankRaw_unique BOGainMultiplication.bo_has_compact_rank rank_bo

theorem rank_compact : HasRankRaw BOGainLimit.gainLimit DotBuchholzReference.O :=
  gain_limit_eq ▸ BOGainSeriesValue.compact_rank

theorem fundamental_sup : (⨆ m, fundamentalGain m) = DotBuchholzReference.O :=
  hasRankRaw_unique BOCalibrationEndpoint.bo_rank_exact_fundamental_gains rank_bo

theorem comparison {n m : ℕ} (h : n+2 ≤ 2^m) :
    L n < H m ∧ H m ≤ fundamentalGain m ∧ fundamentalGain m < L (2^(m+1)+1) := by
  obtain ⟨l,d,u⟩ := bracket estimate h
  rw [DotConeCompactRank.fundamentalGain_exact m]
  refine ⟨l.trans_le d,DotConeCompactRank.mass_normal.strictMono.id_le _,?_⟩
  exact (DotConeCompactRank.mass_normal.strictMono u).trans_eq
    (ConeDownOpusObstruction.mass_L _)

theorem comparison_succ (n : ℕ) :
    L n < fundamentalGain (n+1) :=
  (ConeDownOpusObstruction.lt_height_iff_lt_gain _ _).mp (cuts estimate n)


end LogicUnity.CrossRepo.ConeDownJointStack

#print axioms LogicUnity.CrossRepo.ConeDownJointStack.estimate
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.down_completed
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.height_eq
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.rank_bo
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.stack_eq
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.gain_limit_eq
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.rank_compact
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.fundamental_sup
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.comparison
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.comparison_succ

