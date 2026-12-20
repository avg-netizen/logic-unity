import LogicUnity.CrossRepo.BOPathProductPredecessor

/-!
# Stable extensions after moving the first owner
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


variable {pivot : ℕ}

theorem suitable_upper (h : Form r) (z : suitable r.1=true) : Upper r := by
  cases h with
  | upper z => exact z
  | link l _ => simp [suitable,l] at z

theorem high_gap (v : RowAt i r) (h : Upper r) (good : suitable r.1=true) : 4 ≤ gapLo r := by
  have g : gapLo r=cutLo r := by
    obtain ⟨len,_⟩ := suitable_size v good
    unfold gapLo cutLo fromEnd
    rw [len,show 2*r.2+1-(r.2+2)=r.2-1 by omega]
  rw [g]
  exact h.cut v

theorem lay_stable (old : Valid (stem++V)) (stable : Stable (stem++V))
    (iso : Linked V) (qStable : Stable (stem++U)) : Stable (lay pivot U V) := by
  let f := jump pivot U.length
  intro D r hr suit
  change Triv (((stem++U)++V.map (mapRow f))++D) r
  rcases List.mem_append.mp hr with past|new
  · simpa only [List.append_assoc] using qStable (V.map (mapRow f)++D) r past suit
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp new
    have ss : suitable s.1=true := by simpa only [mapRow,suitable,List.length_map] using suit
    obtain ⟨k,kb,same⟩ := List.getElem_of_mem hs
    have idx : stem.length+k<(stem++V).length := by simp only [List.length_append]; omega
    have natRow := old.rows (stem.length+k) idx
    rw [List.getElem_append_right (Nat.le_add_right ..)] at natRow
    have eB : V[stem.length+k-stem.length]=V[k] := by congr 1; omega
    rw [eB,same] at natRow
    obtain ⟨l,hi,_,_⟩ := gap_bounds natRow ss
    obtain ⟨sz,l2⟩ := suitable_size natRow ss
    have bound : gapHi s≤(stem++V).length := by simp only [List.length_append]; omega
    have g := high_gap natRow (suitable_upper (iso s hs) ss) ss
    have first := (triv_iff_predecessor old l bound).mp (by
      simpa only [List.append_nil] using stable [] s (List.mem_append_right _ hs) ss)
    have a : gapLo (mapRow f s)=f (gapLo s) := map_getD f s.1 (i:=s.2-1) (by omega)
    have b : gapHi (mapRow f s)=f (gapHi s) := map_getD f s.1 (i:=s.2) (by omega)
    apply triv_of_predecessor
    · rw [a,b]
      exact mono pivot U.length l
    · rw [a,b]
      exact (pred_high (U:=U) (D:=D) (pivot:=pivot) old (g.trans l.le) bound).trans_le
        ((mono pivot U.length).monotone first)


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.suitable_upper
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.high_gap
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.lay_stable
