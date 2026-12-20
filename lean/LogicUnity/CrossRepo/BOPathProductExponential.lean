import LogicUnity.CrossRepo.BOPathProductScheme

/-!
# Exponentiation by a whole linked block

The former address 3 now points to 4. A return there raises the
entire linked prefix to the power ω. All other moves are governed
by the same placement theorem as multiplication.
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


theorem Block.large (h : Block U a) (n : 0<U.length) : 1 < a := by
  have v : HasRankRaw stem 1 := leaf_solid.rank
  have e := prefix_gap h.root.valid h.root.stable h.root.free h.rank v
    (List.prefix_append ..) (by simp) (by simp [n])
  exact lt_of_lt_of_le (lt_add_one _) e

theorem Block.positive (h : Block U a) : 0 < a := by
  rcases Nat.eq_zero_or_pos U.length with e|p
  · obtain rfl := List.length_eq_zero_iff.mp e
    rw [hasRankRaw_unique h.rank unit.rank]
    exact zero_lt_one
  exact zero_lt_one.trans (h.large p)

theorem law_pow (h : Block U a) (n : 0 < U.length) :
    Law 1 U a (fun x=>a^x) := by
  have l := h.large n
  refine ⟨opow_one _,fun g=>(isNormal_opow l).map_iSup bddAbove_of_small,?_⟩
  intro W c w s
  rw [show jump 1 U.length 3=4 by simp [jump,Nat.min_eq_left n],opow_mul]
  exact s.omega (one_lt_opow.mpr ⟨l,w.positive.ne'⟩) (by simp [layer,relabel];omega)

theorem Block.opow (h : Block U a) (k : Block V b) (n : 0 < U.length) :
    Block (layer 1 U V) (a^b) :=
  (law_pow h n).apply h k

def selfPower := lay 1 factorRows factorRows

theorem self_tape : selfPower=BOGainLimit.gainLimit++
    [nodeRow 4 9,([4,9,10,11],1),([4,9,10,11,12],2),([10,11,12,13],1),nodeRow 11 13] :=
  by decide

theorem self_rank : Root selfPower ∧ HasRankRaw selfPower (coreBound^coreBound) := by
  have h := factor_block.opow factor_block (by decide)
  rw [selfPower,←as_layer]
  exact ⟨h.root,h.rank⟩

theorem beyond : ceiling < coreBound^coreBound :=
  (isNormal_opow strong).strictMono Series.core_large

theorem self_bound : coreBound^coreBound ≤ allRankSup :=
  below_all self_rank.1.valid self_rank.2


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.large
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.positive
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.law_pow
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.opow
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.self_tape
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.self_rank
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.beyond
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.self_bound
