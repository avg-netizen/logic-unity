import LogicUnity.CrossRepo.BOPathArityPointer

/-!
# A pair of rows for each further coordinate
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


def width (r : ℕ) := 2*r+2

def frame : ℕ → ℕ → ℕ → Pat
  | 0,j,k => pairAt j k
  | r+1,j,k => frame r j k ++ [readAt j k (k+width r),nodeRow j (k+width r+1)]

def grow (r : ℕ) (T : ℕ → Pat) (j : ℕ) := T j ++ frame r j (j+(T j).length)
def embedAt (r : ℕ) (V : Pat) (T : ℕ → Pat) (j : ℕ) :=
  T j ++ placed (frame r j) V (j+(T j).length)

theorem width_pos (r : ℕ) : 0<width r := by unfold width;omega

theorem frame_len (r j k : ℕ) : (frame r j k).length=width r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [frame,List.length_append,ih]
    simp [width,Nat.mul_add,Nat.add_assoc]

theorem grow_len (r : ℕ) (T : ℕ → Pat) (j : ℕ) :
    (grow r T j).length=(T j).length+width r := by rw [grow,List.length_append,frame_len]

theorem grow_zero (T : ℕ → Pat) : grow 0 T=upgrade T := by
  funext j
  rw [upgrade_eq]
  rfl

theorem embed_len (r : ℕ) (V : Pat) (T : ℕ → Pat) (j : ℕ) :
    (embedAt r V T j).length=(T j).length+width r+V.length := by
  simp [embedAt,placed,relabel,frame_len,Nat.add_assoc]

theorem embed_empty (r : ℕ) (T : ℕ → Pat) : embedAt r [] T=grow r T := by
  funext j
  simp [embedAt,placed,relabel,grow]

theorem frame_shift (r : ℕ) (g : 4 < j) (p : j<k) (e : 4<c) (l : c≤k) (d : ℕ) :
    liftAt c d (frame r j k)=frame r (sh c d j) (k+d) := by
  induction r with
  | zero => exact pair_shift g p e l d
  | succ r ih =>
    rw [frame,frame,lift_append,ih]
    have b := width_pos r
    congr 1
    change liftAt c d ([readAt j k (k+width r)] ++ [nodeRow j (k+width r+1)]) =
      [readAt (sh c d j) (k+d) (k+d+width r)] ++ [nodeRow (sh c d j) (k+d+width r+1)]
    rw [lift_append,lift_row (by omega) (by omega) (by omega),
      show k+width r+1+d=k+d+width r+1 by omega]
    congr 1
    simp [liftAt,mapRow,readAt,sh,show 3<c by omega,e,show ¬ k<c by omega,
      show ¬ k+width r<c by omega,show ¬ k+width r+1<c by omega]
    omega


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.width_pos
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.frame_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.grow_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.grow_zero
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.embed_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.embed_empty
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.frame_shift
