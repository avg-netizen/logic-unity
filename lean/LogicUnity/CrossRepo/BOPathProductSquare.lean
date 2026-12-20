import LogicUnity.CrossRepo.BOPathProductRank

/-!
# Five extra literal rows for the square of the BO ordinal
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


open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction

def factorRows : Pat :=
  [nodeRow 3 4,([3,4,5,6],1),BOGainLimit.rooted 6,([5,6,7,8],1),nodeRow 6 8]

theorem gain_linked : Linked factorRows := by
  intro r m
  simp only [factorRows,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact .link (w:=[3,4,5]) rfl (by simp [High])
  · exact .upper ⟨by simp [High],by decide⟩
  · exact .upper ⟨by simp [High,BOGainLimit.rooted],by decide⟩
  · exact .upper ⟨by simp [High],by decide⟩
  · exact .link (w:=[6,8,9]) rfl (by simp [High])

theorem factor_block : Block factorRows coreBound :=
  Block.ofSolid gain_linked seed

def square := put factorRows factorRows

theorem square_tape :
    square=BOGainLimit.gainLimit++
      [nodeRow 3 9,([3,9,10,11],1),([3,9,10,11,12],2),([10,11,12,13],1),nodeRow 11 13] :=
  by decide

theorem square_exact : Root square ∧ HasRankRaw square (coreBound*coreBound) :=
  factor_block.literal factor_block

theorem square_bound : coreBound*coreBound ≤ allRankSup :=
  below_all square_exact.1.valid square_exact.2


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.gain_linked
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.factor_block
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.square_tape
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.square_exact
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.square_bound
