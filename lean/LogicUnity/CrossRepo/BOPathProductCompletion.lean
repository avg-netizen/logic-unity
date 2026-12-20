import LogicUnity.CrossRepo.BOPathProductDraw

/-!
# Completing at any suitable site in the shifted segment

The two insertion lists correspond because both extensions keep
the full three-row prefix.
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


private theorem fullcomp_at {k : ℕ} {r : Row×ℕ} {P : Pat}
    (e : P[k]?=some r) :
    fullcomp P (k+1)=comp P (k+1) (inserted P (gapLo r) (gapHi r)) := by
  unfold fullcomp
  rw [Nat.add_sub_cancel,e]
  rfl

theorem completion_at_cut {U D : Pat} {k : ℕ} (v : Valid (stem++D))
    (iso : Linked D) (hk : k<D.length) (good : suitable D[k].1=true) :
    ∃ Y, fullcomp (stem++D) (k+4)=stem++Y ∧
      fullcomp (lay pivot U D) ((stem++U).length+k+1)=lay pivot U Y ∧ Linked Y := by
  let r := D[k]
  let d := U.length
  let f := jump pivot d
  have rr : RowAt (k+4) r := by
    have h := v.rows (stem.length+k) (by simp only [List.length_append];omega)
    simp only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] at h
    have hh : stem.length+k+1=k+4 := by simp [stem_len];omega
    rw [hh] at h
    exact h
  have rr₁ : (stem++D)[k+3]?=some r := by
    rw [List.getElem?_append_right (by change 3 ≤ k+3;omega),show k+3-stem.length=k by simp [stem_len]]
    exact List.getElem?_eq_getElem hk
  have rr₂ : (lay pivot U D)[(stem++U).length+k]?=some (mapRow f r) := by
    simp only [lay,relabel,List.getElem?_append_right (Nat.le_add_right ..),
      Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem hk,Option.map_some,f,d,r]
  change suitable r.1=true at good
  have rh := suitable_upper (iso r (List.getElem_mem ..)) good
  have low := high_gap rr rh good
  let T := inserted (stem++D) (gapLo r) (gapHi r)
  have bounds := gap_bounds rr good
  have fit : gapHi r ≤ (stem++D).length := by simp [stem_len];omega
  have plan := lay_insertions (U:=U) (pivot:=pivot) v (l:=gapLo r) (by omega) fit
  have lo : gapLo (mapRow f r)=f (gapLo r) := by
    change (r.1.map f).getD (r.2-1) 0=f (r.1.getD (r.2-1) 0)
    exact map_getD _ _ (by have := rr.step_fits;omega)
  have hi : gapHi (mapRow f r)=f (gapHi r) := by
    change (r.1.map f).getD r.2 0=f (r.1.getD r.2 0)
    exact map_getD _ _ (by have := rr.step_fits;omega)
  have te : inserted (lay pivot U D) (gapLo (mapRow f r)) (gapHi (mapRow f r))=T.map f := by
    rw [lo,hi]
    exact plan.symm
  by_cases emp : T=[]
  · exact ⟨D,insertion_empty rr₁ emp,insertion_empty rr₂ (by simp [te,emp]),iso⟩
  let S := T.insertionSort (· ≤ ·)
  have sort : (T.map f).insertionSort (· ≤ ·)=S.map f := by
    symm
    apply List.map_insertionSort
    exact fun x _ y _=>(mono pivot d).le_iff_le.symm
  have live : T.map f ≠ [] := by simpa using emp
  have g1 := splice_relation (k+3) rr₁ emp
  have g2 := splice_relation ((stem++U).length+k) rr₂ live
  rw [sort] at g2
  have highS : High S := by
    intro x hx
    exact (Nat.le_trans (by decide : 3 ≤ 4) low).trans ((inserted_sort v (lo:=gapLo r) fit).2 x hx).1.le
  refine ⟨suffixSplice D k r S,?_,?_,suffix_linked iso rh highS⟩
  · rw [fullcomp_at rr₁]
    exact g1.trans (by simpa only [Nat.add_comm] using (splice_stem (D:=D) (k:=k) r S))
  · rw [fullcomp_at rr₂,te]
    exact g2.trans (splice_lay (pivot:=pivot) (D:=D) (k:=k) (U:=U) r S)


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.completion_at_cut

