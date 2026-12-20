import LogicUnity.CrossRepo.BOPathPositionAbsorption

/-!
# Compiling a finite list of ordinal positions and coefficients

A missing first component marks position zero. Coefficients are
positive. Omit a zero coefficient using V_zero_head. The compiler
reads each mark once and adds the lengths of the two patterns plus
four when both are present.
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

namespace Words
open TransfiniteVeblenCodeSem (Entry V V_cons)
abbrev Mark := Option Pat × Pat
variable {ps : List Mark} {w : List Entry}

inductive Encodes : List Mark → List Entry → Prop
  | nil : Encodes [] []
  | zero {p' w' W' b'} : Block W' b' → Encodes p' w' → Encodes ((none,W')::p') ((0,b')::w')
  | entry {p' w' Y' W' a' b'} : Block Y' a' → Block W' b' → Encodes p' w' →
      Encodes ((some Y',W')::p') ((a',b')::w')

def emit : List Mark → (ℕ → Pat) → (ℕ → Pat)
  | [],T => T
  | (none,W)::p,T => emit p (inscribe pairAt W T)
  | (some Y,W)::p,T => emit p (inscribe (atBlock Y) W T)

def cost : List Mark → ℕ
  | [] => 0
  | (none,W)::p => 2+W.length+cost p
  | (some Y,W)::p => 4+Y.length+W.length+cost p

theorem emit_length (p : List Mark) (T : ℕ → Pat) (j : ℕ) :
    (emit p T j).length=(T j).length+cost p := by
  induction p generalizing T with
  | nil => rfl
  | cons r p ih =>
    obtain ⟨r,W⟩ := r
    cases r <;> simp [emit,cost,ih,inscribe,attach,writeAt,placed,relabel,pairAt,
      atBlock,extendBy,arityPair] <;> omega

theorem Encodes.jumps (k : Encodes ps w) (s : Jumps T F) :
    Jumps (emit ps T) (TransfiniteVeblenCodeSem.V F w) := by
  induction k generalizing T F with
  | nil => exact s
  | zero u _ ih => exact ih (position_zero.coefficient u s)
  | entry u v _ ih => exact ih (linked_level u v s)

theorem Encodes.standard (k : Encodes ps w) (u : Block Y π) (v : Block W b) :
    Jumps (emit ((some Y,W)::ps) epsStep) (TransfiniteVeblenCodeSem.V omegaPower ((π,b)::w)) :=
  k.jumps (linked_standard u v)

end Words

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Words.emit_length
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Words.Encodes.jumps
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Words.Encodes.standard
