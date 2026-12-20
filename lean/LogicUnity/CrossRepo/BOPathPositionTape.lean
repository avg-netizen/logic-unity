import LogicUnity.CrossRepo.BOPathPositionLimit
import LogicUnity.CrossRepo.BOPathIndexGamma

/-!
# One further row after the six-row Γ tape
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

open FiniteArityVeblen (Sec sec_zero sec_props range_sec)
open LogicUnity.Lanes.AstraA6 (higherDerivative higherDerivative_step rangeHierarchy
  rangeHierarchy_zero rangeHierarchy_succ rangeHierarchy_limit rangeHierarchy_stages
  rangeHierarchy_diag_normal finiteVeblen_eq_rangeHierarchy)
variable {z : O} {rnk : ℕ}

open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef diag_normal mem_range_sec sec_fix
  base_fix_of_sec range_sec_mono range_sec_base diag_eq_self_iff)
open TransfiniteVeblenCodeFinite (fin_sec_eq fixAll_succ_iff)
variable {π ρ σ : O} {A B : ℕ → ℕ → Pat}

noncomputable def omegaHeight := nextOf (level ω omegaPower 1) coreBound

theorem core_power : (ω:O)^coreBound=coreBound := by
  have p : (ω:O)^(ε_ coreBound)=ε_ coreBound := eps_range coreBound
  rwa [core_epsilon] at p

theorem omega_block : Block (factorRows++omegaRows epsStep (slot factorRows)) omegaHeight :=
  omega_standard_jump.step factor_block core_power (by decide)

theorem omega_tape : stem++(factorRows++omegaRows epsStep (slot factorRows)) =
    BOGainLimit.gainLimit++[([3,4,9,10],1),nodeRow 9 10,([3,4,9,11,12],2),nodeRow 9 12,
      ([3,4,9,11,13,14],3),nodeRow 9 14,nodeRow 13 15] := by decide

theorem omega_rank :
    HasRankRaw (BOGainLimit.gainLimit++[([3,4,9,10],1),nodeRow 9 10,([3,4,9,11,12],2),
      nodeRow 9 12,([3,4,9,11,13,14],3),nodeRow 9 14,nodeRow 13 15]) omegaHeight :=
  omega_tape ▸ omega_block.rank

theorem gamma_tier : tierRanks (fun x=>ε_ x) coreBound 1 = Γ_ (coreBound+1) := by
  have t := (all_rungs 1 epsilon_jump).step factor_block core_power (by decide)
  have p : grow 1 epsStep (slot factorRows)=gammaStep (slot factorRows) := by decide
  rw [p] at t
  exact hasRankRaw_unique t.rank gamma_block.rank

theorem omega_height : (⨆ n, tierRanks (fun x=>ε_ x) coreBound n) = omegaHeight := by
  rw [omega_sup base_step.normal eps_range,omega_standard,omegaHeight]

theorem gamma_lt_omega : Γ_ (coreBound+1) < omegaHeight := by
  rw [←omega_height,←gamma_tier]
  exact (tier_strict base_step.normal eps_range coreBound (show 1<2 by decide)).trans_le
    (Ordinal.le_iSup _ 2)

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.core_power
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omega_block
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omega_tape
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omega_rank
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.gamma_tier
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omega_height
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.gamma_lt_omega
