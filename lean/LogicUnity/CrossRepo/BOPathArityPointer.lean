import LogicUnity.CrossRepo.BOPathArityLimit

/-!
# One row can return to any intermediate address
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


def readAt (j p k : ℕ) : Row × ℕ := ([3,4,j,p,k,k+1],3)

theorem readAt_at (g : 4<j) (y : j<p) (e : p<k) : RowAt k (readAt j p k) := by
  refine ⟨?_,show 3≤6 by decide,rfl,rfl,show StepAllowed 6 3 by simp [StepAllowed]⟩
  simp [readAt,Increasing,List.pairwise_cons]
  omega

theorem readAt_upper (g : 4<j) (y : j<p) (e : p<k) : Upper (readAt j p k) :=
  ⟨by simp [readAt,High];omega,le_rfl⟩

theorem readAt_entry (g : 4<j) (y : j<p) (e : p<k) (l : i≤j) :
    apEntry (readAt j p k).1 3 i=some (jump (p-3) (k-4) i) := by
  change (if j < i then none else if i<3 then some i else if i<4 then
    (if i∈[3,4,j,p,k,k+1] then some
      ([3,4,j,p,k,k+1].getD ([3,4,j,p,k,k+1].idxOf i+3) 0) else none)
      else some (k+i-4)) = _
  rw [if_neg (by omega)]
  rcases lt_trichotomy i 3 with h|rfl|h
  · rw [if_pos h,id_low _ _ h]
  · rw [show jump (p-3) (k-4) 3=p by rw [jump,if_pos rfl];omega]
    rfl
  · rw [if_neg (by omega),if_neg (by omega),raised _ _ h]
    congr 1
    omega

theorem readAt_remap (g : 4<j) (y : j<p) (e : p<k) (l : ∀ i∈r.1,i≤j) :
    remap (readAt j p k) r=some (mapRow (jump (p-3) (k-4)) r) := by
  have q : ap r.1 (readAt j p k).1 3=some (r.1.map (jump (p-3) (k-4))) := by
    change optMap (apEntry (readAt j p k).1 3) r.1=_
    exact optMap_eq_map fun i h=>readAt_entry g y e (l _ h)
  unfold remap
  rw [show (readAt j p k).2=3 from rfl,q]
  rfl

theorem copy_readAt (v : Valid (stem++U)) (w : Valid (stem++(U++D)))
    (l : 0<U.length) (y : slot U < p) (e : p < slot (U++D)) :
    copied (stem++(U++D)++[readAt (slot U) p (slot (U++D))])=some (lay (p-3) (U++D) U) := by
  have g := slot_gt l
  have z : Valid (stem++(U++D)++[readAt (slot U) p (slot (U++D))]) :=
    valid_snoc w (readAt_at g y e)
  have b := valid_suffix_bounds (B:=U) (U:=stem) v rfl (show stem.length+1=4 from rfl)
  rw [copy_stem z le_rfl,body]
  have sp : spanRows (stem++(U++D)) (readAt (slot U) p (slot (U++D)))=U := by
    change ((stem++(U++D)).drop stem.length).take (slot U-4)=U
    rw [List.drop_left,slot_eq,Nat.add_sub_cancel_left,List.take_left]
  have bound : ∀ r∈U,∀ i∈r.1,i≤slot U := by rw [slot_eq];exact b
  rw [sp,optMap_eq_map (g:=mapRow (jump (p-3) (slot (U++D)-4)))
    (fun r m=>readAt_remap g y e (bound r m)),show slot (U++D)-4=(U++D).length by rw [slot_eq];omega]
  rfl

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.readAt_at
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.readAt_upper
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.readAt_entry
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.readAt_remap
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.copy_readAt
