import LogicUnity.CrossRepo.BOPathAboveFactors

/-!
# Attaching a pointer at the end of a solid block

Separate the local well-formedness conditions from the recursive
calculation of all children.
-/

namespace LogicUnity.CrossRepo.BOPath.Above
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


def push (D : Pat) (i : ℕ) := D ++ [nodeRow i (point D)]

theorem tag (D : Pat) (p : 3 ≤ i) : Raw.case (base++push D i) = .limit := by
  rw [push,← List.append_assoc,case_node,if_neg (by omega : i≠0)]

theorem Solid.push (h : Solid D a) (p : 3 ≤ i) (l : i < point D)
    (r : HasRankRaw (base++Above.push D i) b) (d : NoDel (base++Above.push D i)) :
    Solid (Above.push D i) b := by
  have j : 3 < point D := p.trans_lt l
  refine ⟨⟨by simp [Above.push],?_,?_,?_,r⟩,d⟩
  · rw [Above.push,← List.append_assoc]
    exact valid_snoc h.ok (RankLowerBounds.rowAt_nodeRow j.le (.inr ⟨p,l⟩))
  · rw [Above.push,← List.append_assoc]
    exact stable_append_unsuitable h.st (by simp [nodeRow,show i≠0 by omega,suitable])
  apply isolated_append h.iso
  intro t m
  obtain rfl := List.mem_singleton.mp m
  rw [nodeRow,if_neg (by omega : i≠0)]
  exact .node (z:=[i,point D,point D+1]) rfl (by simp [High];omega)

theorem expand (h : Solid D a) (u : Valid (base++attach D n)) (m : ℕ) :
    E (base++attach D (n+1)) m = some (base++run D n (2^m)) := by
  have c : 0 < (stair (point D) n).length := by simp
  have f : (base++D).length+1=point D := rfl
  have g : base++attach D n=(base++D)++stair (point D) n := by
    simp only [attach,List.append_assoc]
  have bd := valid_suffix_bounds u g f
  rw [attach_succ,← List.append_assoc base,g]
  simpa only [run,layout_copies _ _ c bd,List.append_assoc] using
    (E_suffix f (point_gt h.pos).le c bd (point (attach D n)) m)


end LogicUnity.CrossRepo.BOPath.Above

#print axioms LogicUnity.CrossRepo.BOPath.Above.tag
#print axioms LogicUnity.CrossRepo.BOPath.Above.Solid.push
#print axioms LogicUnity.CrossRepo.BOPath.Above.expand
