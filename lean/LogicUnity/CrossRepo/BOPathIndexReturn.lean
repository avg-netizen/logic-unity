import LogicUnity.CrossRepo.BOPathIndexSubstitution

/-!
# Feeding a whole old block into its own index step

The step begins at j and the new row is at k. The row copies
the interval [4,j), landing the old first owner on j and moving
every higher address by k−4.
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


def back (j k : ℕ) : Row × ℕ := ([3,4,j,k,k+1],2)

theorem back_at (g : 4<j) (e : j<k) : RowAt k (back j k) := by
  refine ⟨?_,show 3≤5 by decide,rfl,rfl,show StepAllowed 5 2 by simp [StepAllowed]⟩
  simp [back,Increasing,List.pairwise_cons]
  omega

theorem back_upper (g : 4<j) (e : j<k) : Upper (back j k) :=
  ⟨by simp [back,High];omega,le_rfl⟩

theorem back_entry (g : 4<j) (e : j<k) (l : i≤j) :
    apEntry (back j k).1 2 i=some (jump (j-3) (k-4) i) := by
  change (if j < i then none else if i<3 then some i else if i<4 then
    (if i∈[3,4,j,k,k+1] then some
      ([3,4,j,k,k+1].getD ([3,4,j,k,k+1].idxOf i+2) 0) else none)
      else some (k+i-4)) = _
  rw [if_neg (by omega)]
  rcases lt_trichotomy i 3 with h|rfl|h
  · rw [if_pos h,id_low _ _ h]
  · rw [show jump (j-3) (k-4) 3=j by rw [jump,if_pos rfl];omega]
    rfl
  · rw [if_neg (by omega),if_neg (by omega),raised _ _ h]
    congr 1
    omega

theorem back_remap (g : 4<j) (e : j<k) (l : ∀ i∈r.1,i≤j) :
    remap (back j k) r=some (mapRow (jump (j-3) (k-4)) r) := by
  have q : ap r.1 (back j k).1 2=some (r.1.map (jump (j-3) (k-4))) := by
    change optMap (apEntry (back j k).1 2) r.1=_
    exact optMap_eq_map fun i h=>back_entry g e (l _ h)
  unfold remap
  rw [show (back j k).2=2 from rfl,q]
  rfl

theorem copy_back (v : Valid (stem++U)) (w : Valid (stem++(U++D)))
    (l : 0<U.length) (n : 0<D.length) :
    copied (stem++(U++D)++[back (slot U) (slot (U++D))])=some (lay (slot U-3) (U++D) U) := by
  have g := slot_gt l
  have e : slot U < slot (U++D) := by rw [slot_add];omega
  have z : Valid (stem++(U++D)++[back (slot U) (slot (U++D))]) :=
    valid_snoc w (back_at g e)
  have b := valid_suffix_bounds (B:=U) (U:=stem) v rfl (show stem.length+1=4 from rfl)
  rw [copy_stem z le_rfl,body]
  have sp : spanRows (stem++(U++D)) (back (slot U) (slot (U++D)))=U := by
    change ((stem++(U++D)).drop stem.length).take (slot U-4)=U
    rw [List.drop_left,slot_eq,Nat.add_sub_cancel_left,List.take_left]
  have bound : ∀ r∈U,∀ i∈r.1,i≤slot U := by rw [slot_eq];exact b
  rw [sp,optMap_eq_map (g:=mapRow (jump (slot U-3) (slot (U++D)-4)))
    (fun r m=>back_remap g e (bound r m)),show slot (U++D)-4=(U++D).length by rw [slot_eq];omega]
  rfl


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.back_at
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.back_upper
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.back_entry
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.back_remap
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.copy_back
