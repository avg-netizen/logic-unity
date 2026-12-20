import LogicUnity.CrossRepo.BOPathProductEpsilon

/-!
# A single transient row for self-exponentiation

The row [3,4,j,j+1]/1 at the next owner j changes address 3 to 4
and shifts all the higher addresses by j minus 4. This is exactly
the second placement of a linked block in itself.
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
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


def slot (U : Pat) := (stem++U).length+1

theorem slot_eq (U : Pat) : slot U = 4+U.length := by simp [slot];omega

theorem stub_at (g : 4 < j) : RowAt j (stub j) := by
  refine ⟨?_,show 3≤4 by decide,rfl,rfl,?_⟩
  · simp [stub,Increasing,List.pairwise_cons];omega
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)

theorem stub_form (g : 4 < j) : Upper (stub j) :=
  ⟨by simp [stub,High];omega,le_rfl⟩

theorem stub_entry (d : ℕ) (pos : 0 < d) (l : k ≤ 4+d) :
    apEntry (stub (4+d)).1 1 k=some (jump 1 d k) := by
  change (if 4+d < k then none else if k<3 then some k else if k<4 then
    (if k∈[3,4,4+d,4+d+1] then some
      ([3,4,4+d,4+d+1].getD ([3,4,4+d,4+d+1].idxOf k+1) 0) else none)
      else some (4+d+k-4)) = _
  rw [if_neg (by omega)]
  rcases lt_trichotomy k 3 with h|rfl|h
  · rw [if_pos h,id_low _ _ h]
  · rw [show jump 1 d 3=4 by simp [jump,Nat.min_eq_left pos]]
    rfl
  · rw [if_neg (by omega),if_neg (by omega),raised _ _ h]
    congr 1
    omega

theorem stub_remap (d : ℕ) (pos : 0 < d) (l : ∀ x ∈ r.1, x ≤ 4+d) :
    remap (stub (4+d)) r=some (mapRow (jump 1 d) r) := by
  have e : ap r.1 (stub (4+d)).1 1=some (r.1.map (jump 1 d)) := by
    change optMap (apEntry (stub (4+d)).1 1) r.1=_
    exact optMap_eq_map fun x h=>stub_entry _ pos (l _ h)
  unfold remap
  rw [show (stub (4+d)).2=1 from rfl,e]
  rfl

theorem diagonal_copy (v : Valid (stem++U)) (n : 0 < U.length) :
    copied (stem++U++[stub (slot U)])=some (stem++layer 1 U U) := by
  have g : 4 < slot U := by rw [slot_eq];omega
  have z : Valid (stem++U++[stub (slot U)]) := valid_snoc v (stub_at g)
  have b := valid_suffix_bounds (B:=U) (U:=stem) v rfl (show stem.length+1=4 from rfl)
  rw [copy_stem z (by exact le_rfl),body]
  have span : spanRows (stem++U) (stub (slot U))=U := by
    change ((stem++U).drop stem.length).take (slot U-4)=U
    rw [List.drop_left,slot_eq,Nat.add_sub_cancel_left,List.take_length]
  rw [span,slot_eq,optMap_eq_map (g:=mapRow (jump 1 U.length)) (fun r m=>stub_remap _ n (b r m))]
  simp only [Option.map_some,layer,relabel,List.append_assoc]


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.slot_eq
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.stub_at
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.stub_form
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.stub_entry
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.stub_remap
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.diagonal_copy
