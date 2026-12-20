import LogicUnity.CrossRepo.BOPathArityDiagonal

/-!
# A return to the first address after the old segment reads its whole input as the coordinate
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


def stepAt (r : ℕ) (T : ℕ → Pat) (j : ℕ) := grow r T j++
  [readAt j (j+(T j).length) (j+(grow r T j).length)]

theorem step_len (r : ℕ) (T : ℕ → Pat) (j : ℕ) :
    (stepAt r T j).length=(T j).length+width r+1 := by
  rw [stepAt,List.length_append,grow_len]
  rfl

theorem grow_next (r : ℕ) (T : ℕ → Pat) : grow (r+1) T=capStep (stepAt r T) := by
  funext j
  simp [capStep,stepAt,grow,frame,frame_len,Nat.add_assoc]

theorem Segment.grow (s : Segment T) (r : ℕ) : Segment (Product.grow r T) := by
  rw [←embed_empty];exact s.embedAt _ _

theorem Segment.stepAt (s : Segment T) (r : ℕ) : Segment (Product.stepAt r T) := by
  have p := s.grow r
  constructor
  · intro j g
    obtain ⟨R,e⟩ := p.head _ g
    unfold Product.stepAt
    rw [e]
    exact ⟨_,rfl⟩
  intro j g c e l d
  have w := p.shift j g c e l d
  have len : (Product.grow r T (j+d)).length=(Product.grow r T j).length := by rw [←w,lift_len]
  have t : (T (j+d)).length=(T j).length := by rw [←s.shift _ g _ e l,lift_len]
  rw [Product.stepAt,Product.stepAt,lift_append,w,len,t]
  congr 1
  simp [liftAt,mapRow,readAt,sh,show 3<c by omega,e,show ¬ j<c by omega,
    show ¬j+(T j).length<c by omega,show ¬j+(Product.grow r T j).length<c by omega,
    show ¬j+(Product.grow r T j).length+1<c by omega]
  omega

theorem Rung.moving (u : Rung rnk) (s : Jumps T F)
    (h : Block U z) (e : (ω:O)^z=z) (l : 0<U.length) :
    Block (U++stepAt rnk T (slot U)) (climbSec rnk F z) := by
  have g := slot_gt l
  have p : slot U < slot (U++T (slot U)) := by
    rw [slot_add]
    exact Nat.lt_add_of_pos_right (s.pos g)
  have q : slot (U++T (slot U)) < slot (U++grow rnk T (slot U)) := by
    rw [slot_add,slot_add,grow_len,←Nat.add_assoc]
    exact Nat.lt_add_of_pos_right (width_pos _)
  have b := (u s).step h e l
  have w := (u.coordinate h s).step h e l
  rw [embedAt_at] at w
  have cp := copy_readAt h.root.valid b.root.valid l p q
  rw [←as_layer] at cp
  rw [stepAt,←List.append_assoc,←slot_add,←slot_add]
  exact transient_rank b (readAt_upper g p q) (readAt_at g p q)
    (stable_append_unsuitable b.root.stable (by simp [suitable,readAt])) cp w.root w.rank


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.step_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.grow_next
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Segment.grow
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Segment.stepAt
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Rung.moving
