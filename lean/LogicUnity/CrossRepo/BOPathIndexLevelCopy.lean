import LogicUnity.CrossRepo.BOPathIndexDiagonal

/-!
# Copying the current block into the Veblen level with one step-three row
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


def readLevel (j k : ℕ) : Row × ℕ := ([3,4,j,k-2,k,k+1],3)

theorem readLevel_at (g : 4<j) (e : j+2<k) : RowAt k (readLevel j k) := by
  refine ⟨?_,show 3≤6 by decide,rfl,rfl,show StepAllowed 6 3 by simp [StepAllowed]⟩
  simp [readLevel,Increasing,List.pairwise_cons]
  omega

theorem readLevel_upper (g : 4<j) (e : j+2<k) : Upper (readLevel j k) :=
  ⟨by simp [readLevel,High];omega,le_rfl⟩

theorem readLevel_entry (g : 4<j) (e : j+2<k) (l : i≤j) :
    apEntry (readLevel j k).1 3 i=some (jump (k-2-3) (k-4) i) := by
  change (if j < i then none else if i<3 then some i else if i<4 then
    (if i∈[3,4,j,k-2,k,k+1] then some
      ([3,4,j,k-2,k,k+1].getD ([3,4,j,k-2,k,k+1].idxOf i+3) 0) else none)
      else some (k+i-4)) = _
  rw [if_neg (by omega)]
  rcases lt_trichotomy i 3 with h|rfl|h
  · rw [if_pos h,id_low _ _ h]
  · rw [show jump (k-2-3) (k-4) 3=k-2 by rw [jump,if_pos rfl];omega]
    rfl
  · rw [if_neg (by omega),if_neg (by omega),raised _ _ h]
    congr 1
    omega

theorem readLevel_remap (g : 4<j) (e : j+2<k) (l : ∀ i∈r.1,i≤j) :
    remap (readLevel j k) r=some (mapRow (jump (k-2-3) (k-4)) r) := by
  have q : ap r.1 (readLevel j k).1 3=some (r.1.map (jump (k-2-3) (k-4))) := by
    change optMap (apEntry (readLevel j k).1 3) r.1=_
    exact optMap_eq_map fun i h=>readLevel_entry g e (l _ h)
  unfold remap
  rw [show (readLevel j k).2=3 from rfl,q]
  rfl

theorem copy_readLevel (v : Valid (stem++U)) (w : Valid (stem++(U++D)))
    (l : 0<U.length) (n : 2<D.length) :
    copied (stem++(U++D)++[readLevel (slot U) (slot (U++D))])=some (lay (slot (U++D)-2-3) (U++D) U) := by
  have g := slot_gt l
  have e : slot U + 2 < slot (U++D) := by rw [slot_add];omega
  have z : Valid (stem++(U++D)++[readLevel (slot U) (slot (U++D))]) :=
    valid_snoc w (readLevel_at g e)
  have b := valid_suffix_bounds (B:=U) (U:=stem) v rfl (show stem.length+1=4 from rfl)
  rw [copy_stem z le_rfl,body]
  have sp : spanRows (stem++(U++D)) (readLevel (slot U) (slot (U++D)))=U := by
    change ((stem++(U++D)).drop stem.length).take (slot U-4)=U
    rw [List.drop_left,slot_eq,Nat.add_sub_cancel_left,List.take_left]
  have bound : ∀ r∈U,∀ i∈r.1,i≤slot U := by rw [slot_eq];exact b
  rw [sp,optMap_eq_map (g:=mapRow (jump (slot (U++D)-2-3) (slot (U++D)-4)))
    (fun r m=>readLevel_remap g e (bound r m)),show slot (U++D)-4=(U++D).length by rw [slot_eq];omega]
  rfl

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.readLevel_at
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.readLevel_upper
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.readLevel_entry
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.readLevel_remap
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.copy_readLevel
