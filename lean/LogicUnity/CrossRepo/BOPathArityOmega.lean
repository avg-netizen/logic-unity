import LogicUnity.CrossRepo.BOPathArityAcross

/-!
# The first value beyond every finite arity

The actual indices of the literal children are cofinal powers of two.
Their supremum selects the first common fixed point strictly above the
input, even when that input is already a common fixed point.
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

theorem omega_normal (F : O → O) : IsNormal (atOmega F) := isNormal_derivFamily _

theorem omega_mem (v : IsNormal F) (e : EpsilonRange F) :
    x ∈ Set.range (atOmega F) ↔ ∀ i, tiers F i x=x := mem_range_derivFamily (tier_normal v e)

theorem omega_eps (v : IsNormal F) (e : EpsilonRange F) : EpsilonRange (atOmega F) := by
  intro a
  have p := (omega_mem v e (x:=atOmega F a)).mp ⟨a,rfl⟩ 0
  have u : (ω:O)^tiers F 0 (atOmega F a)=tiers F 0 (atOmega F a) := e.sec v _ _ _
  rwa [p] at u

theorem omega_sections (v : IsNormal F) (e : EpsilonRange F)
    (t : x ∈ Set.range (atOmega F)) (n : ℕ) (a : b<x) : Sec n F b x=x :=
  across_one v e n ⟨x,(omega_mem v e).mp t _⟩ a

theorem omega_sup (v : IsNormal F) (e : EpsilonRange F) (z : O) :
    (⨆ n, tierRanks F z n)=nextOf (atOmega F) z := by
  have h := next_spec (omega_normal F) z
  have p := (omega_mem v e).mp h.1.2
  refine le_antisymm (Ordinal.iSup_le fun i=>(next_spec (tier_normal v e i) z).2
    ⟨h.1.1,_,p i⟩) (h.2 ⟨((next_spec (tier_normal v e 0) z).1.1).trans_le
      (Ordinal.le_iSup (tierRanks F z) 0),(omega_mem v e).mpr ?_⟩)
  intro i
  have s := tier_normal v e i
  refine le_antisymm ?_ s.strictMono.le_apply
  rw [s.map_iSup bddAbove_of_small]
  refine Ordinal.iSup_le fun j=>?_
  let k := i+j+1
  have a : tiers F i (tierRanks F z k)=tierRanks F z k :=
    tier_fixed v e (show i<k by unfold k;omega) (next_spec (tier_normal v e k) z).1.2
  exact ((s.monotone ((tier_strict v e z).monotone
    (show j≤k by unfold k;omega))).trans_eq a).trans (Ordinal.le_iSup (tierRanks F z) k)

theorem omega_dyadic (v : IsNormal F) (e : EpsilonRange F) (z : O) :
    (⨆ n : ℕ, tierRanks F z (2^(n+1)))=nextOf (atOmega F) z := by
  rw [dyadic_subseq (tier_strict v e z).monotone,omega_sup v e]

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omega_normal
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omega_mem
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omega_eps
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omega_sections
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omega_sup
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omega_dyadic
