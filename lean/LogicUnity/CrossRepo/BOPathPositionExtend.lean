import LogicUnity.CrossRepo.BOPathPositionRead

/-!
# Writing an increment to an ordinal position

Earlier labels j and k must survive when the whole frame moves.
Both labels stay fixed if only the increment is copied.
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

def extendBy (V : Pat) (A : ℕ → ℕ → Pat) (j k : ℕ) :=
  A j k ++ placed (arityPair j k) V (k+(A j k).length)

theorem arityPair_move (g : 4<j) (e : 4<c) (l : c ≤ i) (d k : ℕ) :
    liftAt c d (arityPair j k i)=arityPair (sh c d j) (sh c d k) (i+d) := by
  change liftAt c d ([readAt j k i]++[nodeRow j (i+1)]) =
    [readAt (sh c d j) (sh c d k) (i+d)]++[nodeRow (sh c d j) (i+d+1)]
  rw [lift_append,lift_row (by omega) (by omega) (by omega),
    show i+1+d=i+d+1 by omega]
  congr 1
  simp [liftAt,mapRow,readAt,sh,show 3<c by omega,e,show ¬i<c by omega,
    show ¬ i+1<c by omega]
  omega

theorem Frames.extend (t : Frames A) (V : Pat) : Frames (extendBy V A) := by
  constructor
  · intro j k
    rw [extendBy,List.length_append]
    exact Nat.add_pos_left (t.pos _ _) _
  intro j k g p c e l d
  have u := t.shift g p e l d
  have m : (A (sh c d j) (k+d)).length=(A j k).length := by rw [←u,lift_len]
  have y := arityPair_move (i:=k+(A j k).length) g e (by omega) d k
  rw [show sh c d k=k+d from if_neg (by omega)] at y
  rw [extendBy,extendBy,lift_append,u,m,write_shift (by omega) e (by omega) y (show 0<2 by decide)]
  rw [show k+d+(A j k).length=k+(A j k).length+d by omega]

theorem extend_eq (A : ℕ → ℕ → Pat) (T : ℕ → Pat) :
    attach (extendBy [] A) T=capStep (withReader A T) := by
  funext j
  simp [capStep,withReader,attach,extendBy,placed,relabel,arityPair,Nat.add_assoc]

theorem Position.succ (t : Position A π) : Position (extendBy [] A) (π+1) := by
  refine ⟨t.toFrames.extend _,?_⟩
  intro T F s
  refine ⟨(t.toFrames.extend _).attach s.toSegment,level_normal s.normal s.eps _ _,
    s.eps.atLevel s.normal _ _,?_⟩
  intro U z h e l
  rw [extend_eq,cap_eq,←sliding_sup s.normal s.eps]
  exact Block.close (t.read s h e l) ((t.toFrames.reader s.toSegment).pos (slot_gt l))
    (fun m=>t.copies s h e l _)

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.arityPair_move
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Frames.extend
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.extend_eq
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Position.succ
