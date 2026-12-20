import LogicUnity.CrossRepo.BOPathArityAll

/-!
# Common fixed points of an increasing sequence of sections

Passing up one arity forces closure under every smaller index at the
previous arity. This makes each new stage a strict upper bound on the
preceding least value above any chosen ordinal.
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

noncomputable def tiers (F : O → O) (n : ℕ) := Sec n F 1
noncomputable def atOmega (F : O → O) := derivFamily (tiers F)
noncomputable def tierRanks (F : O → O) (z : O) (n : ℕ) := nextOf (tiers F n) z

theorem tier_normal (v : IsNormal F) (e : EpsilonRange F) (n : ℕ) :
    IsNormal (tiers F n) := sec_normal v e n _

theorem across_one (v : IsNormal F) (e : EpsilonRange F) (n : ℕ)
    (t : x ∈ Set.range (tiers F (n+1))) (a : b<x) : Sec n F b x=x := by
  unfold tiers at t
  rw [sec_successor v e] at t
  have j := (mem_range_deriv (secLine_normal v e n)).mp t
  unfold secLine at j
  simpa only [j] using sec_lower v e n a 0

theorem across (v : IsNormal F) (e : EpsilonRange F) (l : n<m)
    (t : x ∈ Set.range (tiers F m)) (a : b<x) : Sec n F b x=x := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with p|p
    · subst m
      exact across_one v e _ t a
    have w : (ω:O)^x=x := by
      obtain ⟨u,rfl⟩ := t
      exact e.sec v _ _ _
    exact ih p ⟨x,across_one v e m t (one_lt_omega0.trans_le (epsilon_ge w))⟩

theorem tier_fixed (v : IsNormal F) (e : EpsilonRange F) (l : n<m)
    (t : x ∈ Set.range (tiers F m)) : tiers F n x=x := by
  have w : (ω:O)^x=x := by
    obtain ⟨u,rfl⟩ := t
    exact e.sec v _ _ _
  exact across v e l t (one_lt_omega0.trans_le (epsilon_ge w))

theorem tier_strict (v : IsNormal F) (e : EpsilonRange F) (z : O) :
    StrictMono (tierRanks F z) := by
  intro i j l
  have h := next_spec (tier_normal v e j) z
  have w : (ω:O)^(tierRanks F z j)=tierRanks F z j := by
    obtain ⟨u,t⟩ := h.1.2
    unfold tierRanks
    rw [←t]
    exact e.sec v _ _ _
  have d := tier_normal v e i
  exact ((next_spec d z).2 ⟨(lt_add_one z).trans_le d.strictMono.le_apply,_,rfl⟩).trans_lt
    ((d.strictMono ((eps_limit w).add_one_lt h.1.1)).trans_eq (tier_fixed v e l h.1.2))

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.tier_normal
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.across_one
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.across
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.tier_fixed
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.tier_strict
