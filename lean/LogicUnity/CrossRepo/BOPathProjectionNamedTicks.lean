import LogicUnity.CrossRepo.BOPathProjectionOverhead
import LogicUnity.CrossRepo.BOPathLiteralBO

/-!
# Counting only materializations already has height C at BO
-/

namespace LogicUnity.CrossRepo.BOPath.Projection
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawNodeProjection RawPointerAccessible RawNumericLeaves
open JointPinsFullDemandReduction (allRankSup)
open Above.Words (pure_bound cap cap_lt)
variable {s t : O}
open Above.Product
open Alexander313.Carlson (coreBound)
open Calibration (omega_value large_value)

theorem eps_ticks (p : Root P) (r : HasRankRaw P a) (l : Raw.case P=.limit)
    (e : (ω:O)^a=a) (g : ε₀<a) : ticks P=a := by
  apply ticks_exact p r l
  have add := add_omega0_opow (g.trans_eq e.symm)
  rw [e] at add
  refine le_antisymm ?_ (isNormal_mul_right (show (0:O)<ε₀ from cap_lt 0)).strictMono.le_apply
  calc
    ε₀*a ≤ (ω:O)^(ε₀:O)*ω^a := by rw [e];exact mul_le_mul_left (right_le_opow _ one_lt_omega0) _
    _ = a := by rw [←opow_add,add,e]

theorem named_bo : ticks Named.bo=coreBound :=
  eps_ticks bo HeightWilkenTrace.rank_coreBound (by decide) core_power Series.core_large

theorem compact_bo : ticks (stem++factorRows)=coreBound :=
  eps_ticks factor_block.root factor_block.rank (by decide) core_power Series.core_large

theorem six : ticks (stem++(factorRows++gammaStep (slot factorRows)))=Γ_ (coreBound+1) := by
  refine eps_ticks gamma_block.root gamma_block.rank (by decide) ?_ ?_
  · rw [←gamma_tier]
    exact Literal.epsilon_of_jump (all_rungs 1 epsilon_jump) _
  · rw [←gamma_tier]
    exact Series.core_large.trans (next_spec (all_rungs 1 epsilon_jump).normal _).1.1

theorem seven : ticks (stem++(factorRows++omegaRows epsStep (slot factorRows)))=
    level ω omegaPower 1 (coreBound+1) :=
  (eps_ticks omega_block.root omega_block.rank (by decide) (Literal.epsilon_of_jump omega_standard_jump _)
    (Series.core_large.trans (next_spec omega_standard_jump.normal _).1.1)).trans omega_value

theorem eight : ticks (stem++(factorRows++largeRows epsStep (slot factorRows)))=
    largeVeblen (coreBound+1) :=
  (eps_ticks large_block.root large_block.rank (by decide) large_power
    (Series.core_large.trans large_spec.1.1)).trans large_value

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.eps_ticks
#print axioms LogicUnity.CrossRepo.BOPath.Projection.named_bo
#print axioms LogicUnity.CrossRepo.BOPath.Projection.compact_bo
#print axioms LogicUnity.CrossRepo.BOPath.Projection.six
#print axioms LogicUnity.CrossRepo.BOPath.Projection.seven
#print axioms LogicUnity.CrossRepo.BOPath.Projection.eight
