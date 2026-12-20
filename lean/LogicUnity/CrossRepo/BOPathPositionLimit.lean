import LogicUnity.CrossRepo.BOPathArityFirstLimit
import LogicUnity.CrossRepo.BOPathArityStandard
import LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite

/-!
# Agreement with the transfinite Veblen code at position ω

The finite sections with index one characterize the range of the
transfinite section on the whole universe.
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

noncomputable abbrev level := TransfiniteVeblenCodeSem.Sec

theorem by_range (u : IsNormal F) (v : IsNormal G) (p : Set.range F=Set.range G) :
    F=G := by rw [←enumOrd_range u.strictMono,p,enumOrd_range v.strictMono]

theorem first_mem (v : IsNormal F) (p : 0<F 0) :
    x ∈ Set.range (level π F 1) ↔ FixAll π F x := by
  rw [level,mem_range_sec π v p one_ne_zero]
  constructor
  · intro h
    simpa only [sec_zero_coef] using h 0 zero_lt_one
  intro h b l
  rwa [Order.lt_one_iff.mp l,sec_zero_coef]

theorem first_omega (v : IsNormal F) (p : 0<F 0) :
    x ∈ Set.range (level ω F 1) ↔ ∀ n : ℕ, x ∈ Set.range (Sec (n+1) F 1) := by
  rw [first_mem v p]
  have e (n : ℕ) : Sec (n+1) F 1 = level ((n:O)+1) F 1 := by rw [fin_sec_eq _ v p];simp [level]
  constructor
  · intro h n
    rw [e,first_mem v p,fixAll_succ_iff _ v p]
    exact h.2 _ (natCast_lt_omega0 n)
  intro h
  have t (n : ℕ) := h n
  simp only [e,first_mem v p] at t
  refine ⟨(t 0).1,?_⟩
  intro q l
  obtain ⟨n,rfl⟩ := lt_omega0.mp l
  exact (t n).2 _ (lt_add_one _)

theorem omega_eq (v : IsNormal F) (e : EpsilonRange F) : atOmega F=level ω F 1 := by
  refine by_range (omega_normal _) (TransfiniteVeblenCodeSem.sec_normal ω v (e.pos 0) 1) ?_
  ext x
  rw [omega_mem v e,first_omega v (e.pos 0)]
  constructor
  · exact fun h i=>⟨x,h _⟩
  intro h i
  exact tier_fixed v e (Nat.lt_succ_self _) (h i)

theorem omega_standard : atOmega (fun x=>ε_ x)=level ω omegaPower 1 := by
  rw [omega_eq base_step.normal eps_range]
  refine by_range (TransfiniteVeblenCodeSem.sec_normal ω base_step.normal (eps_range.pos 0) _)
    (TransfiniteVeblenCodeSem.sec_normal ω power_normal power_positive _) ?_
  ext x
  rw [first_omega base_step.normal (eps_range.pos 0),first_omega power_normal power_positive]
  simp only [eps_section _ zero_lt_one]

theorem omega_standard_jump : Jumps (omegaRows epsStep) (level ω omegaPower 1) :=
  omega_standard ▸ epsilon_jump.omega

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.by_range
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.first_mem
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.first_omega
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omega_eq
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omega_standard
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omega_standard_jump
