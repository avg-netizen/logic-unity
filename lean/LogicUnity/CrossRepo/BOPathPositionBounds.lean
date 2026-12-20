import LogicUnity.CrossRepo.BOPathPositionLV

/-!
# Bounds from the large Veblen tape

The new attained rank dominates the previous limit of finite arities.
Every finite transfinite symbol with lower positions and coefficients
acts below it on all smaller arguments.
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

theorem below_large (p : π<largeHeight) (l : b<largeHeight) :
    level π omegaPower b largeHeight=largeHeight := by
  have u := large_spec.1.2.2 π p
  change level π omegaPower largeHeight 0=largeHeight at u
  have f := (sec_fix π power_normal power_positive l
    (show largeHeight ∈ Set.range (level π omegaPower largeHeight) from ⟨0,u⟩)).1
  exact f

theorem large_power : (ω:O)^largeHeight=largeHeight := by
  have t := below_large large_spec.1.2.1 large_spec.1.2.1
  rw [level,sec_zero_coef] at t
  exact t

theorem large_closed {K : List TransfiniteVeblenCodeSem.Entry}
    (d : TransfiniteVeblenCodeSem.Dec K)
    (p : ∀ q∈K,q.1<largeHeight) (l : ∀ q∈K,q.2<largeHeight) (s : x<largeHeight) :
    TransfiniteVeblenCodeSem.V omegaPower K x < largeHeight :=
  ((TransfiniteVeblenCodeSem.V_normal power_normal power_positive K).strictMono s).trans_eq
    (TransfiniteVeblenCodeSem.absorb K power_normal power_positive d p l
      ⟨large_power,large_spec.1.2.2⟩)

theorem large_limit : Order.IsSuccLimit largeHeight := eps_limit large_power

theorem above_level (p : π<largeHeight) (l : b<largeHeight) :
    nextOf (level π omegaPower b) coreBound < largeHeight := by
  have n := TransfiniteVeblenCodeSem.sec_normal π power_normal power_positive b
  have h := large_spec.1.1
  exact ((next_spec n coreBound).2
    ⟨(lt_add_one coreBound).trans_le n.strictMono.le_apply,_,rfl⟩).trans_lt
    ((n.strictMono (large_limit.add_one_lt h)).trans_eq (below_large p l))

theorem omega_lt_large : omegaHeight < largeHeight :=
  above_level ((epsilon_ge core_power).trans_lt large_spec.1.1) (strong.trans large_spec.1.1)

theorem large_lt_all : largeHeight < allRankSup := by
  have h := large_jump.step large_block large_power (by decide)
  exact (next_spec large_jump.normal largeHeight).1.1.trans_le (below_all h.root.valid h.rank)

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.below_large
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_power
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_closed
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_limit
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.above_level
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omega_lt_large
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_lt_all
