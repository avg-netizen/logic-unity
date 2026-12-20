import LogicUnity.CrossRepo.BOPathPositionCopies

/-!
# Linked coefficients at an arbitrary supplied ordinal position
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

def Coefficient (A : ℕ → ℕ → Pat) (π : O) (V : Pat) (b : O) :=
  ∀ ⦃T F⦄, Jumps T F → Jumps (inscribe A V T) (level π F b)

theorem Coefficient.iter (u : Coefficient A π V b) (s : Jumps T F) (n : ℕ) :
    Jumps ((inscribe A V)^[n] T) (level π F (b*(n : O))) := by
  induction n with
  | zero => simpa only [Nat.cast_zero,mul_zero,level,sec_zero_coef,
      Function.iterate_zero_apply] using s
  | succ n ih =>
    have w := u ih
    rw [level_rebase s.normal s.eps] at w
    rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one]
    exact w

theorem Coefficient.first (t : Frames A) (k : Block V b) (u : Coefficient A π V b) :
    Coefficient A π (V++[nodeRow 3 (slot V)]) (b*ω) := by
  intro T F s
  refine ⟨(t.write _).attach s.toSegment,level_normal s.normal s.eps _ _,
    s.eps.atLevel s.normal _ _,?_⟩
  intro U z h e l
  obtain ⟨strict,cof⟩ := dyadic_cofinal k.positive
  have p := (u s).step h e l
  rw [inscribe_open] at p
  change Block _ (afterAt (level π F) z (b*ω))
  rw [inscribe_open,placed_first _ _ _ (t.pos _ _),(by_coefficient s.normal s.eps π).sup strict cof]
  refine Block.close p ?_ fun m=>?_
  · rw [placed,List.length_append]
    exact Nat.add_pos_left (t.pos _ _) _
  rw [inscribe_iter t s.toSegment l]
  exact (u.iter s (2^(m+1))).step h e l

theorem Position.coefficient (t : Position A π) (k : Block V b) : Coefficient A π V b := by
  refine linked_induction (C:=Coefficient A π) (fun _ _ a u=>u.first t.toFrames a) ?_ k
  intro W c j w ih T F s
  refine ⟨(t.toFrames.write _).attach s.toSegment,level_normal s.normal s.eps _ _,
    s.eps.atLevel s.normal _ _,?_⟩
  intro U z h e l
  rw [inscribe_layer]
  apply lift_other (φ:=afterAt (level π F) z) j w ((t.atOne s).step h e l)
  · exact fun g p=>(by_coefficient s.normal s.eps π).sup g p z
  intro D a r X g u
  rw [←inscribe_layer]
  exact (ih r g u s).step h e l

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Coefficient.iter
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Coefficient.first
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Position.coefficient
