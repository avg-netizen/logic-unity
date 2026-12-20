import LogicUnity.CrossRepo.BOPathPositionVariation

/-!
# Repeatedly taking the current rank as coefficient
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

noncomputable def sliding (π : O) (F : O → O) (x : O) := afterAt (level π F) x x

theorem sliding_up (v : IsNormal F) (e : EpsilonRange F) (π x : O) :
    x<sliding π F x := (next_spec (level_normal v e π x) x).1.1

theorem sliding_eps (v : IsNormal F) (e : EpsilonRange F) (π : O) :
    EpsilonRange (sliding π F) := by
  intro x
  obtain ⟨i,w⟩ := (next_spec (level_normal v e π x) x).1.2
  unfold sliding afterAt
  rw [←w]
  exact e.atLevel v _ _ _

theorem sliding_sup (v : IsNormal F) (e : EpsilonRange F) (π z : O) :
    (⨆ n : ℕ, (sliding π F)^[2^(n+1)] z)=nextOf (firstLevel F (π+1)) z := by
  rw [first_succ v e]
  refine next_orbit (diag_normal _ v (e.pos 0)) (sliding_up v e π) ?_ ?_ z
  · intro x
    obtain ⟨i,w⟩ := (next_spec (level_normal v e π x) x).1.2
    exact ((level_normal v e π x).monotone (zero_le (a:=i))).trans_eq w
  intro x y l h
  change level π F y 0=y at h
  have t : (ω:O)^y=y := by
    have u := e.atLevel v π y 0
    rwa [h] at u
  have s := level_normal v e π x
  have f := level_smaller v e π l 0
  rw [h] at f
  exact ((next_spec s x).2 ⟨(lt_add_one x).trans_le s.strictMono.le_apply,_,rfl⟩).trans_lt
    ((s.strictMono ((eps_limit t).add_one_lt l)).trans_eq f)

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.sliding_up
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.sliding_eps
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.sliding_sup
