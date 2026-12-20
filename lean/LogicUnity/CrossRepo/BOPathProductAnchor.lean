import LogicUnity.CrossRepo.BOPathProductTransfer

/-!
# The fixed anchor at address three

Its entire earlier block is copied. The original factor and its
substitution therefore take the same final multiplication by ω.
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
variable {pivot : ℕ}
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


theorem Block.ofSolid (s : Linked U) (h : Solid (leaf++U) a) : Block U a := by
  have e : stem++U=base++(leaf++U) := List.append_assoc ..
  exact ⟨s,e.symm ▸ h.root,e.symm ▸ h.rank⟩

theorem Linked.node (s : Linked U) (hi : 3 ≤ p) (lt : p < i) : Linked (U++[nodeRow p i]) := by
  refine Linked.cat.mpr ⟨s,?_⟩
  intro r m
  obtain rfl := List.mem_singleton.mp m
  rw [nodeRow,if_neg (show p≠0 by omega)]
  refine Form.link (w:=[p,i,i+1]) rfl ?_
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

theorem Block.first (h : Block U a) :
    Block (U++[nodeRow 3 ((stem++U).length+1)]) (a*ω) := by
  have e : point (leaf++U)=(stem++U).length+1 := by rw [point,←List.append_assoc];rfl
  refine Block.ofSolid (h.linked.node le_rfl (by simp)) ?_
  have r := basic.step h.powered
  rwa [push,e,List.append_assoc] at r

theorem layer_node (big : 4 ≤ (stem++D).length+1) (lo : 3 ≤ p) :
    layer pivot U (D++[nodeRow p ((stem++D).length+1)])=
      layer pivot U D++[nodeRow (jump pivot U.length p) ((stem++layer pivot U D).length+1)] := by
  have e : (stem++layer pivot U D).length+1=(stem++D).length+1+U.length := by
    simp [layer,relabel]
    omega
  rw [e]
  apply List.append_cancel_left (as:=stem)
  rw [as_layer,lay_node _ _ lo big,←List.append_assoc,as_layer]

variable {φ : O → O}

theorem transfer_first (law : Law pivot U a φ) (k : Block (D++[nodeRow 3 ((stem++D).length+1)]) b)
    (ih : Prev pivot U φ (stem++(D++[nodeRow 3 ((stem++D).length+1)]))) :
    Block (layer pivot U (D++[nodeRow 3 ((stem++D).length+1)])) (φ b) := by
  obtain ⟨c,j,e⟩ := k.prefix
  have small := ih.short j e (by intro eq;have := congrArg List.length eq;simp at this)
  rw [hasRankRaw_unique k.rank j.first.rank,layer_node (by simp) le_rfl]
  exact law.first j small


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.ofSolid
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Linked.node
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.first
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.layer_node
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.transfer_first

