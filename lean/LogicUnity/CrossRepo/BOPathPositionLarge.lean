import LogicUnity.CrossRepo.BOPathPositionSelf

/-!
# The derivative along the position axis

This works relative to any linked jump and can itself be used
as the input jump to another construction.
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

noncomputable def largeOn (F : O → O) := deriv (Decreasing.initial (firstLevel F))
def largeRows (T : ℕ → Pat) := capStep (movePosition T)

theorem axis_normal (v : IsNormal F) (e : EpsilonRange F) :
    IsNormal (Decreasing.initial (firstLevel F)) :=
  (by_position v e).initial_normal fun _=>(e.atLevel v _ _).pos 0

theorem large_mem (v : IsNormal F) (e : EpsilonRange F) :
    x ∈ Set.range (largeOn F) ↔ FixAll x F x := by
  rw [largeOn,mem_range_deriv (axis_normal v e),
    (by_position v e).initial_mem (fun _=>(e.atLevel v _ _).pos 0),firstLevel,first_mem v (e.pos 0)]

theorem Jumps.axis_copies (s : Jumps T F) (h : Block U z)
    (e : (ω:O)^z=z) (l : 0<U.length) (n : ℕ) :
    Block (sequence U (movePosition T (slot U)) n)
      ((Decreasing.ascend (firstLevel F))^[n] z) := by
  induction n with
  | zero => rw [sequence_zero];exact h
  | succ n ih =>
    have r : (ω:O)^((Decreasing.ascend (firstLevel F))^[n] z)=
        (Decreasing.ascend (firstLevel F))^[n] z := by
      cases n with
      | zero => exact e
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact (by_position s.normal s.eps).ascend_eps (fun _=>s.eps.atLevel s.normal _ _) _
    rw [s.toSegment.movePosition.repeat_step l,Function.iterate_succ_apply']
    exact s.self_position ih r (by simp only [sequence,List.length_append];omega)

theorem Jumps.large (s : Jumps T F) : Jumps (largeRows T) (largeOn F) := by
  have m : EpsilonRange (Decreasing.initial (firstLevel F)) :=
    fun x=>s.eps.atLevel s.normal x 1 0
  refine ⟨s.toSegment.movePosition.cap,isNormal_deriv _,m.derive (axis_normal s.normal s.eps),?_⟩
  intro U z h e l
  rw [largeRows,cap_eq,largeOn,←(by_position s.normal s.eps).ascend_sup
    (fun _=>s.eps.atLevel s.normal _ _)]
  exact Block.close (s.self_position h e l) (s.toSegment.movePosition.pos (slot_gt l))
    (fun m=>s.axis_copies h e l _)

theorem largeRows_len (T : ℕ → Pat) (j : ℕ) :
    (largeRows T j).length=(T j).length+6 := by
  simp [largeRows,capStep,movePosition,attach,atBlock,extendBy,placed,relabel,pairAt,arityPair]

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.axis_normal
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_mem
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Jumps.axis_copies
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Jumps.large
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.largeRows_len
