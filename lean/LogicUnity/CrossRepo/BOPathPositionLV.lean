import LogicUnity.CrossRepo.BOPathPositionLarge
import LogicUnity.CrossRepo.BOPathPositionTape

/-!
# An eight-row rank with the existing large Veblen range

The first value is LV of TransfiniteVeblenCodeSurj. A jump over
the compact BO block selects the first element of LVset above C.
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

open TransfiniteVeblenCodeSurj (LV LVset LV_mem LV_isLeast)

noncomputable def largeVeblen := largeOn (fun x=>ε_ x)

theorem large_jump : Jumps (largeRows epsStep) largeVeblen := epsilon_jump.large

theorem large_range : Set.range largeVeblen=LVset := by
  ext x
  rw [largeVeblen,large_mem base_step.normal eps_range]
  rcases eq_or_lt_of_le (zero_le (a:=x)) with rfl|p
  · exact iff_of_false (fun h=>(eps_range.pos 0).ne' h.1) (fun h=>(lt_irrefl _ h.1))
  rw [←first_mem base_step.normal (eps_range.pos 0),standard_level p zero_lt_one,
    first_mem power_normal power_positive]
  refine ⟨fun h=>⟨p,h.2⟩,fun h=>⟨?_,h.2⟩⟩
  exact base_fix_of_sec 0 power_normal power_positive p ⟨0,h.2 0 p⟩

theorem large_zero : largeVeblen 0=LV := by
  have r : largeVeblen 0 ∈ LVset := large_range ▸ (show largeVeblen 0 ∈ Set.range largeVeblen from ⟨_,rfl⟩)
  have p := LV_mem
  rw [←large_range] at p
  obtain ⟨x,t⟩ := p
  exact le_antisymm ((large_jump.normal.monotone zero_le).trans_eq t) (LV_isLeast.2 r)

noncomputable def largeHeight := nextOf largeVeblen coreBound

theorem large_spec : IsLeast {x | coreBound<x ∧ x ∈ LVset} largeHeight := by
  rw [←large_range]
  exact next_spec large_jump.normal _

theorem large_block : Block (factorRows++largeRows epsStep (slot factorRows)) largeHeight :=
  large_jump.step factor_block core_power (by decide)

theorem large_tape : stem++(factorRows++largeRows epsStep (slot factorRows)) =
    BOGainLimit.gainLimit++[([3,4,9,10],1),nodeRow 9 10,([3,4,9,11,12],2),nodeRow 9 12,
      ([3,4,9,11,13,14],3),nodeRow 9 14,([3,4,9,13,15,16],3),nodeRow 9 16] := by decide

theorem large_rank :
    HasRankRaw (BOGainLimit.gainLimit++[([3,4,9,10],1),nodeRow 9 10,([3,4,9,11,12],2),
      nodeRow 9 12,([3,4,9,11,13,14],3),nodeRow 9 14,([3,4,9,13,15,16],3),nodeRow 9 16]) largeHeight :=
  large_tape ▸ large_block.rank

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_jump
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_range
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_zero
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_spec
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_block
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_tape
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_rank
