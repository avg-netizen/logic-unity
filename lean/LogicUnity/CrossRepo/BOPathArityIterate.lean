import LogicUnity.CrossRepo.BOPathArityTranslate

/-!
# Iterating one coordinate through a return to the first link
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


def Rung (r : ℕ) := ∀ ⦃T F⦄, Jumps T F → Jumps (grow r T) (Sec r F 1)

def Coordinate (r : ℕ) (V : Pat) (b : O) :=
  ∀ ⦃T F⦄, Jumps T F → Jumps (embedAt r V T) (Sec r F b)

def Prior (r : ℕ) (P : Pat) :=
  ∀ ⦃W : Pat⦄ ⦃c : O⦄, Block W c → ∀ ⦃X⦄, StepR rawStep X P →
    Reaches X (stem++W) → Coordinate r W c

theorem Prior.short (ih : Prior rnk P) (k : Block W x)
    (e : Reaches P (stem++W)) (ne : P≠stem++W) : Coordinate rnk W x := by
  cases e with
  | refl => exact False.elim (ne rfl)
  | tail w r => exact ih k r w

theorem Coordinate.pow (u : Coordinate rnk V b) (s : Jumps T F) (n : ℕ) :
    Jumps ((embedAt rnk V)^[n] T) (Sec rnk F (b*(n : O))) := by
  induction n with
  | zero => simpa only [Nat.cast_zero,mul_zero,sec_zero _ s.normal (s.eps.pos 0),
      Function.iterate_zero_apply] using s
  | succ n ih =>
    have w := u ih
    rw [sec_rebase s.normal s.eps] at w
    rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one]
    exact w

theorem Coordinate.first (u : Coordinate rnk V b) (k : Block V b) :
    Coordinate rnk (V++[nodeRow 3 (slot V)]) (b*ω) := by
  intro T F s
  refine ⟨s.toSegment.embedAt _ _,sec_normal s.normal s.eps _ _,s.eps.sec s.normal _ _,?_⟩
  intro U z h e l
  let f (m : ℕ) := b*((2^(m+1) : ℕ) : O)
  have strict (m : ℕ) : f m < b*ω :=
    (isNormal_mul_right k.positive).strictMono (natCast_lt_omega0 _)
  have cof : b*ω=⨆ m,f m := by
    unfold f
    rw [dyadic_subseq (f:=fun n : ℕ=>b*(n : O)) (by
      intro i j v
      exact mul_le_mul_right (by exact_mod_cast v) _),←Ordinal.mul_iSup,iSup_natCast]
  have p := (u s).step h e l
  rw [embedAt_open] at p
  change Block _ (past rnk F z (b*ω))
  rw [embedAt_first,past_limit s.normal s.eps _ strict cof]
  refine Block.close p (by simp [placed,frame_len,width]) fun m=>?_
  rw [frame_iter _ s.toSegment l]
  exact (u.pow s (2^(m+1))).step h e l


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Prior.short
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Coordinate.pow
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Coordinate.first
