import LogicUnity.CrossRepo.BOPathPositionSeries

/-!
# Any linked block can increase the ordinal position by its rank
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

def Increment (V : Pat) (b : O) := ∀ ⦃A π⦄, Position A π → Position (extendBy V A) (π+b)

theorem Increment.iter (u : Increment V b) (t : Position A π) (n : ℕ) :
    Position ((extendBy V)^[n] A) (π+b*(n : O)) := by
  induction n with
  | zero => simpa using t
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one,←add_assoc]
    exact u ih

theorem Increment.first (k : Block V b) (u : Increment V b) :
    Increment (V++[nodeRow 3 (slot V)]) (b*ω) := by
  intro A π t
  refine ⟨t.toFrames.extend _,?_⟩
  intro T F s
  refine ⟨(t.toFrames.extend _).attach s.toSegment,level_normal s.normal s.eps _ _,
    s.eps.atLevel s.normal _ _,?_⟩
  intro U z h e l
  obtain ⟨strict,cof⟩ := dyadic_cofinal k.positive
  have w := ((u t).atOne s).step h e l
  rw [extend_open] at w
  change Block _ (shifted π F z (b*ω))
  rw [extend_open,placed_first (arityPair (slot U) (slot (U++T (slot U)))) _ _ (show 0<2 by decide),shifted_sup s.normal s.eps π strict cof]
  refine Block.close w ?_ fun m=>?_
  · rw [placed,List.length_append]
    exact Nat.add_pos_left (show 0<2 by decide) _
  rw [extend_iter t.toFrames s.toSegment l]
  exact ((u.iter t (2^(m+1))).atOne s).step h e l

theorem Block.increment (k : Block V b) : Increment V b := by
  refine linked_induction (C:=Increment) (fun _ _ a u=>u.first a) ?_ k
  intro W c j w ih A π t
  refine ⟨t.toFrames.extend _,?_⟩
  intro T F s
  refine ⟨(t.toFrames.extend _).attach s.toSegment,level_normal s.normal s.eps _ _,
    s.eps.atLevel s.normal _ _,?_⟩
  intro U z h e l
  rw [extend_layer]
  apply lift_other (φ:=shifted π F z) j w ((t.succ.atOne s).step h e l)
  · exact fun g p=>shifted_sup s.normal s.eps π g p z
  intro D a r X g u
  rw [←extend_layer]
  exact ((ih r g u t).atOne s).step h e l

def atBlock (V : Pat) := extendBy V pairAt

theorem Block.position (k : Block V b) : Position (atBlock V) b := by
  have p := k.increment position_zero
  rw [zero_add] at p
  exact p

theorem linked_level (k : Block V a) (w : Block W b) (s : Jumps T F) :
    Jumps (inscribe (atBlock V) W T) (level a F b) := k.position.coefficient w s

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Increment.iter
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Increment.first
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.increment
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.position
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.linked_level
