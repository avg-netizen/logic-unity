import LogicUnity.CrossRepo.BOPathPositionOffset
import LogicUnity.CrossRepo.BOPathCalibrateWord

/-!
# Reading the compiled list above the compact BO pattern

If each of the two coordinates of each entry is below C, the
compiler reads the list at C+1. Placing a further linked pattern
of rank a reads the same list at C+a.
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


theorem Jumps.from_core (s : Jumps T F) (f : F coreBound=coreBound) :
    Block (factorRows++T (slot factorRows)) (F (coreBound+1)) :=
  s.advances.step (show Block factorRows (F coreBound) by rw [f];exact factor_block) (by decide)

theorem Jumps.index_core (s : Jumps T F) (f : F coreBound=coreBound) (u : Block U a) :
    Block (factorRows++placed T U (slot factorRows)) (F (coreBound+a)) :=
  s.advances.index u (show Block factorRows (F coreBound) by rw [f];exact factor_block) (by decide)

namespace Words
open TransfiniteVeblenCodeSem (Entry V_cons)
open TransfiniteVeblenCodeSem renaming V → value
variable {ps : List Mark} {w : List Entry}

open Calibration (Bounded epsilon)

theorem Encodes.fixed (k : Encodes ps w) (l : Bounded w) :
    value omegaPower (seeded w) coreBound=coreBound := by
  rw [←k.read]
  obtain ⟨_,_,h⟩ := epsilon.word l
  exact h.core

theorem Encodes.at_one (k : Encodes ps w) (l : Bounded w) :
    Block (factorRows++emit ps epsStep (slot factorRows))
      (value omegaPower (seeded w) (coreBound+1)) :=
  k.power.from_core (k.fixed l)

theorem Encodes.at_index (k : Encodes ps w) (l : Bounded w) (u : Block U a) :
    Block (factorRows++placed (emit ps epsStep) U (slot factorRows))
      (value omegaPower (seeded w) (coreBound+a)) :=
  k.power.index_core (k.fixed l) u

theorem Encodes.at_standard (k : Encodes ps w) (u : Block Y π) (v : Block W b)
    (l : Bounded ((π,b)::w)) (g : Block U a) :
    Block (factorRows++placed (emit ((some Y,W)::ps) epsStep) U (slot factorRows))
      (value omegaPower ((π,b)::w) (coreBound+a)) :=
  (k.standard u v).index_core (Calibration.word_core l) g

theorem index_length (ps : List Mark) (U : Pat) :
    (placed (emit ps epsStep) U (slot factorRows)).length=2+cost ps+U.length := by
  simp [placed,relabel,emit_length,epsStep]

end Words

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Jumps.from_core
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Jumps.index_core
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Words.Encodes.fixed
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Words.Encodes.at_one
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Words.Encodes.at_index
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Words.Encodes.at_standard
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Words.index_length
